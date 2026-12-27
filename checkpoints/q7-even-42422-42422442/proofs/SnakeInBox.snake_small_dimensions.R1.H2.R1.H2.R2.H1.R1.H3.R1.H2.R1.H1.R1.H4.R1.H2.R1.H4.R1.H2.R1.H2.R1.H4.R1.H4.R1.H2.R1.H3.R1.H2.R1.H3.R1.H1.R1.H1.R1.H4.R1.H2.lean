import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s38780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315699) (lf 801734202898137130) (lf 57349)) (node (lf 105014166282383) (lf 878297594512916496) (lf 105014166282383) (lf 105014166282383)) (node (lf 66524816023593) (lf 86869740519454) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632852) (lf 1080977167783411776) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 84122371432583) (lf 8389369917) (lf 7010555472807673069606) (lf 84122371432583)) (node (lf 10994736881380184383498) (lf 10939760692) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 35738356244511) (lf 918844280247222312) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 950357387842568212) (lf 6510321741) (lf 6510321741))) (node (node (lf 26939175854089) (lf 3309863) (lf 9002857881465015205936) (lf 26939175854089)) (node (lf 105015105904783) (lf 136352529088632) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535120437257) (lf 6863008546213539004462) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 6567788562548890320904) (lf 16577847527) (lf 16577847527))) (node (node (lf 12282159251) (lf 3359055) (lf 8781713142954398154832) (lf 12282159251)) (node (lf 3825639475) (lf 1080943083728535568) (lf 3825639475) (lf 3825639475)) (node (lf 100949364644899552838074382) (lf 136347495694388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 7010555459613533536270) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 1335431) (lf 136355885498596) (lf 1044931881311469616) (lf 1335431)) (node (lf 3557138473) (lf 878297595452440606) (lf 3557138473) (lf 3557138473)) (node (lf 33539064487979) (lf 927828391100006430) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 9150503904843137646664) (lf 581655) (lf 581655))) (node (node (lf 1663115) (lf 8389402689) (lf 7674692302657953431590) (lf 1663115)) (node (lf 7315267629) (lf 102265521143866) (lf 7315267629) (lf 7315267629)) (node (lf 12819292335) (lf 131949717749800) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 950356289807319082) (lf 942183) (lf 942183))) (node (node (lf 97317584773263) (lf 3162419) (lf 7674692309255023198258) (lf 97317584773263)) (node (lf 35737416622121) (lf 79173159026704) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912455598217) (lf 9150485876150976970798) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 8707655911099364409352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 101715094462601) (lf 3473751) (lf 101715094462601) (lf 101715094462601)) (node (lf 93091568025198314593337364) (lf 783709906368053272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 9150485880549023481910) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 765699907515662356) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221568645) (lf 2023607) (lf 1044936279357980728) (lf 13221568645)) (node (lf 10847144912192706764806) (lf 13087014952) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 105015911276715) (lf 95661001654312) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 954875279510765644) (lf 5973385289) (lf 5973385289))) (node (node (lf 1679493) (lf 3293449) (lf 8560081977201117233194) (lf 1679493)) (node (lf 61026184060971) (lf 10939760704) (lf 61026184060971) (lf 61026184060971)) (node (lf 614467) (lf 819749698503360556) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 950360688390766642) (lf 1990819) (lf 1990819))) (node (node (lf 82814444134824463330082835) (lf 3277113) (lf 9002857885863061717048) (lf 82814444134824463330082835)) (node (lf 91880723694654925561987088) (lf 819734301314039824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181295691) (lf 1116988373421981742) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 7231979435594699227144) (lf 7181262891) (lf 7181262891))) (node (node (lf 3959676955) (lf 3211625) (lf 3959676955) (lf 3959676955)) (node (lf 135802102669491) (lf 1116976278525181976) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750363153) (lf 918836583665762362) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 6936768486617095995412) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11208417415) (lf 1121531563521802424) (lf 1062957274937262148) (lf 11208417415)) (node (lf 31338833174537) (lf 95668451147822) (lf 31338833174537) (lf 31338833174537)) (node (lf 33539064504365) (lf 100062001020968) (lf 33539064504365) (lf 33539064504365)) (node (lf 679963) (lf 1080980467123880020) (lf 679963) (lf 679963))) (node (node (lf 113810124972175) (lf 3359007) (lf 6936777509209513541680) (lf 113810124972175)) (node (lf 61027123585039) (lf 113260637421646) (lf 61027123585039) (lf 61027123585039)) (node (lf 8412634141899923931268) (lf 918828888426643500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408787) (lf 3506497) (lf 8707800054874742849596) (lf 14295408787)) (node (lf 1466419) (lf 900799096754339856) (lf 1466419) (lf 1466419)) (node (lf 13758980293) (lf 8322023476) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630630988) (lf 792721504877281294) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12684894357) (lf 3178869) (lf 12684894357) (lf 12684894357)) (node (lf 35737953558581) (lf 86869740421150) (lf 35737953558581) (lf 35737953558581)) (node (lf 941365585509941392) (lf 1080966173472718906) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507057660081) (lf 8707709960891962720276) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 90119) (lf 64329148440629) (lf 882798996190953514) (lf 90119)) (node (lf 855771900802187414) (lf 89619862126608) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94300641405253634983526424) (lf 819742001921966110) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9003002018649834406084) (lf 1080980466318344256) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 110511187435657) (lf 16846282943) (lf 9002803832771928522790) (lf 110511187435657)) (node (lf 8633913991695816810658) (lf 100066497658934) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 34638576148527) (lf 112156629106728) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369933) (lf 116010289201200) (lf 8389369933) (lf 8389369933))) (node (node (lf 1225023080250851336) (lf 3244331) (lf 8707908134668730171440) (lf 1225023080250851336)) (node (lf 131404458746023) (lf 711647908646338576) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754527527676485877828) (lf 837765192497971246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 3490127) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299827) (lf 819738698689347608) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858267791) (lf 837769590544482358) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503521126143666798638) (lf 7010564466812788293646) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 1597579) (lf 136355885383892) (lf 828760198708920370) (lf 1597579)) (node (lf 6778429485) (lf 900827138461597726) (lf 6778429485) (lf 6778429485)) (node (lf 94905178124558541550665754) (lf 9150539910550412492830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777863) (lf 927851482723237960) (lf 1777863) (lf 1777863))) (node (node (lf 11476885643) (lf 7584096321) (lf 8560145025396877279270) (lf 11476885643)) (node (lf 12684992683) (lf 112161125400640) (lf 12684992683) (lf 12684992683)) (node (lf 35738356260921) (lf 783720897457799212) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 950363986388828202) (lf 1925349) (lf 1925349))) (node (node (lf 11879456905) (lf 3309875) (lf 7674701316454277955634) (lf 11879456905)) (node (lf 62126769446959) (lf 774698309066784784) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668971721) (lf 927837187193028654) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 8560090965708674318344) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 119309428007061) (lf 3375457) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638441930791) (lf 1116976278525083672) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434569) (lf 918834387863830582) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 846764700808478740) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1105927) (lf 8121131065) (lf 882808891795603516) (lf 1105927)) (node (lf 819750800901554310) (lf 107213926957100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 138001528610987) (lf 1080959575597105192) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 1080976069077368908) (lf 6510288921) (lf 6510288921))) (node (node (lf 17043571204107) (lf 3293455) (lf 8707664936990316838954) (lf 17043571204107)) (node (lf 34637904994319) (lf 927851487487967304) (lf 34637904994319) (lf 34637904994319)) (node (lf 1613893) (lf 837764097012875308) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1098994319904112696) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013756563) (lf 3506491) (lf 9002947957855609290808) (lf 12013756563)) (node (lf 91882494649641645491159056) (lf 837748701971038224) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15772262603) (lf 1116992771199516724) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8560226073697495678984) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269899) (lf 3178861) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 918817895189413912) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553901350691461298454544) (lf 1080966172667019322) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584161873) (lf 6936777493816350752788) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 13745036271623) (lf 2056315) (lf 1098992669026058320) (lf 13745036271623)) (node (lf 7046832169) (lf 107214061666350) (lf 7046832169) (lf 7046832169)) (node (lf 68723839311925) (lf 900822184887795752) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608356753915930) (lf 136347764326496) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113811198697611) (lf 3490079) (lf 6936804530807277813808) (lf 113811198697611)) (node (lf 105015240155307) (lf 116559172304980) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302198343) (lf 954857685445673004) (lf 5302198343) (lf 5302198343)) (node (lf 1099008067021611204) (lf 792721504474628104) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 14295408773) (lf 3195205) (lf 8781695117560772362300) (lf 14295408773)) (node (lf 11289920813158069854226) (lf 918813495263854608) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14832771277) (lf 954875276826345524) (lf 14832771277) (lf 14832771277)) (node (lf 132507057873101) (lf 855771899660582926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1548437) (lf 3342709) (lf 1548437) (lf 1548437)) (node (lf 35737953558569) (lf 774706005648179230) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080978823225868432) (lf 109957605818432) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 792724804620124198) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 9518817189505810874372) (lf 68727329300533) (lf 1071950180540858410) (lf 9518817189505810874372)) (node (lf 10805829785) (lf 107212048400400) (lf 10805829785) (lf 10805829785)) (node (lf 16644513974) (lf 918821190502973470) (lf 16644513974) (lf 16644513974)) (node (lf 9003002017000365523092) (lf 136347495694400) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 900803497552822404) (lf 16779165886) (lf 8560090982201348735014) (lf 900803497552822404)) (node (lf 1417261) (lf 107214598537270) (lf 1417261) (lf 1417261)) (node (lf 11732417495893935570990) (lf 1080977167783411752) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 794719) (lf 116011631378500) (lf 794719) (lf 794719))) (node (node (lf 1225023082331250696) (lf 3408175) (lf 9003083061446384140336) (lf 1225023082331250696)) (node (lf 8781442908838841073806) (lf 711647914283483152) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912455614661) (lf 918829986595995694) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 6936741458422261956616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330573011789929414664) (lf 3375445) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094107701) (lf 83571205537816) (lf 4094107701) (lf 4094107701)) (node (lf 131405532684431) (lf 918834384642506806) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 7231970431693979353102) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1089541) (lf 7986798647) (lf 936846589766008882) (lf 1089541)) (node (lf 1315106070263562244) (lf 89620801880094) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 105016045559979) (lf 86869740879902) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 109959485063240) (lf 2023635) (lf 2023635))) (node (node (lf 1417355) (lf 3252619) (lf 8781695105466144456742) (lf 1417355)) (node (lf 130304812916909) (lf 116559171977280) (lf 130304812916909) (lf 130304812916909)) (node (lf 4362592313) (lf 837764092583641132) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 1062965521945559082) (lf 1925351) (lf 1925351))) (node (node (lf 14027202705) (lf 3506485) (lf 8707800049377184710706) (lf 14027202705)) (node (lf 62125695672361) (lf 9150368766067990708240) (lf 62125695672361) (lf 62125695672361)) (node (lf 8560262142083443769540) (lf 954858784957300782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 8560117987306438590472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 119309428007049) (lf 3490145) (lf 119309428007049) (lf 119309428007049)) (node (lf 65425170161703) (lf 9150404799263056248856) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843434513) (lf 9150539923744552026166) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946225) (lf 1044923084413141012) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 4765048839) (lf 136905775554745) (lf 1071960076145508412) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 107213927448620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224227824150620029082) (lf 4295393320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 1117005965339394126) (lf 16711885013) (lf 16711885013))) (node (node (lf 43433863553039) (lf 3522833) (lf 7231970447087142141994) (lf 43433863553039)) (node (lf 25841409253391) (lf 109962102538312) (lf 25841409253391) (lf 25841409253391)) (node (lf 97926681115943859833552900) (lf 954857684640202796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1062952873400983612) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801155093) (lf 3162431) (lf 8707718990081450033212) (lf 46732801155093)) (node (lf 132503030849681) (lf 927820693310537744) (lf 132503030849681) (lf 132503030849681)) (node (lf 1679437) (lf 102262903357492) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 8781695088973470040072) (lf 16846250155) (lf 16846250155))) (node (node (lf 12550660251) (lf 3342701) (lf 12550660251) (lf 12550660251)) (node (lf 100617327796375) (lf 1080947480969609240) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912858316945) (lf 918836586887086138) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 6936804515414115024916) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 40134926016521) (lf 2056379) (lf 1099008062188847212) (lf 40134926016521)) (node (lf 57727649128457) (lf 109962102112308) (lf 57727649128457) (lf 57727649128457)) (node (lf 95509714830349899919687724) (lf 102262903357480) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1728715) (lf 950362884595482632) (lf 1728715) (lf 1728715))) (node (node (lf 113811198828687) (lf 3227941) (lf 8707691961886615994416) (lf 113811198828687)) (node (lf 97318524477583) (lf 131954482479200) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512007) (lf 94566322274348) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 855771899257929736) (lf 7047274567) (lf 7047274567))) (node (node (lf 1677910023) (lf 3342661) (lf 7674728344649111994430) (lf 1677910023)) (node (lf 133603213631667) (lf 9150512881256066826256) (lf 133603213631667) (lf 133603213631667)) (node (lf 15906611405) (lf 954876376337989684) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 1098966279539032078) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 990895282853200020) (lf 3219847) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 66524279136281) (lf 783713203023888414) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745107) (lf 927853678659469376) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 855775199403425830) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335429) (lf 112434676543674628493180980) (lf 846773497706807344) (lf 1335429)) (node (lf 88521290481808) (lf 89620398997528) (lf 88521290481808) (lf 88521290481808)) (node (lf 16644513944) (lf 1080950779504230430) (lf 16644513944) (lf 16644513944)) (node (lf 729111) (lf 136347764326464) (lf 729111) (lf 729111))) (node (node (lf 2885804043) (lf 8389599329) (lf 8560118003799113007142) (lf 2885804043)) (node (lf 4094009387) (lf 918841538850160698) (lf 4094009387) (lf 4094009387)) (node (lf 12819325111) (lf 131948912312360) (lf 12819325111) (lf 12819325111)) (node (lf 843877) (lf 950352991003951142) (lf 843877) (lf 843877))) (node (node (lf 14026940559) (lf 3178801) (lf 8781478939281100046386) (lf 14026940559)) (node (lf 26941189365801) (lf 918813493921382416) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912455614601) (lf 1080959575597252654) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 6936768480020026228744) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 84122774184073) (lf 3539285) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074901) (lf 774702705234247704) (lf 4094074901) (lf 4094074901)) (node (lf 1071971074416623758) (lf 1080963973643763766) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194287) (lf 8781496933888400261134) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630683653) (lf 16712130743) (lf 1098976176351641650) (lf 4630683653)) (node (lf 30239724199943) (lf 10939269160) (lf 30239724199943) (lf 30239724199943)) (node (lf 103916399648923) (lf 837764092583575592) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023575) (lf 8855365009061525962828) (lf 2023575) (lf 2023575))) (node (node (lf 1417361) (lf 3350935) (lf 6789194546121779052586) (lf 1417361)) (node (lf 1433647) (lf 131952334995520) (lf 1433647) (lf 1433647)) (node (lf 4362575921) (lf 6863008545114027376684) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 846773492539424816) (lf 1990891) (lf 1990891))) (node (node (lf 114910844690577) (lf 3424567) (lf 7674692312553558081592) (lf 114910844690577)) (node (lf 35737416572945) (lf 927820693310439440) (lf 35737416572945) (lf 35737416572945)) (node (lf 8560262142083443769480) (lf 1116988373153349678) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 8560136001704948105224) (lf 1925227) (lf 1925227))) (node (node (lf 7969822186296669536392) (lf 3195235) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93696104730989123407757334) (lf 900803493190172696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192781) (lf 100063880413238) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 6789149498030877360148) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 13355786375) (lf 136905641107641) (lf 1071961175657136190) (lf 13355786375)) (node (lf 7046766631) (lf 107214061174830) (lf 7046766631) (lf 7046766631)) (node (lf 1548349) (lf 6442876968) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 1117005965608026190) (lf 16711884953) (lf 16711884953))) (node (node (lf 87420906365067) (lf 3293461) (lf 8781496949281563050026) (lf 87420906365067)) (node (lf 61026049810447) (lf 112163273048140) (lf 61026049810447) (lf 61026049810447)) (node (lf 125908377247941) (lf 94566322012204) (lf 125908377247941) (lf 125908377247941)) (node (lf 958565) (lf 7674485120582419595272) (lf 958565) (lf 958565))) (node (node (lf 10182981059645083369476) (lf 3350935) (lf 8560172059089269456956) (lf 10182981059645083369476)) (node (lf 1080961229026328720) (lf 1116971880478670864) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12249052440094493458500) (lf 116553870213172) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727060930637) (lf 6789068429939049660430) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269909) (lf 3285391) (lf 1269909) (lf 1269909)) (node (lf 9076626847213796245654) (lf 86865713889310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579145) (lf 954865383906115642) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 7010609506107596963860) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 79791760605864921497911300) (lf 8389615677) (lf 9002776811174164250662) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 10939531316) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685099180) (lf 6442975272) (lf 12685099180) (lf 12685099180)) (node (lf 1663131) (lf 950352989393338382) (lf 1663131) (lf 1663131))) (node (node (lf 7600842271574581174410) (lf 3162407) (lf 7674692308155511570480) (lf 7600842271574581174410)) (node (lf 131403519221903) (lf 13087244384) (lf 131403519221903) (lf 131403519221903)) (node (lf 8486430125394151096454) (lf 95661807009838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1062937482117349384) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671562903) (lf 3342667) (lf 8707800059272789360708) (lf 10671562903)) (node (lf 1089973376620322978) (lf 1080943082923098128) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644900102929465414) (lf 1080980466318344244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218401956012) (lf 8707610878401625505806) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10551960982613777399822) (lf 3539325) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 31339638497305) (lf 86865713987614) (lf 31339638497305) (lf 31339638497305)) (node (lf 1744981) (lf 1117004865827602496) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1062940782262845478) (lf 16846332147) (lf 16846332147)))))) (node (node (node (node (node (lf 90117) (lf 9224480056519836713138) (lf 828755800662409258) (lf 90117)) (node (lf 105014032031887) (lf 89619861864464) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524816023577) (lf 6863008537417445982238) (lf 66524816023577) (lf 66524816023577)) (node (lf 134704738771141) (lf 1117005965339246656) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 110511187370119) (lf 68727329366077) (lf 7674638259462424887334) (lf 110511187370119)) (node (lf 10994736881380318601226) (lf 13087244340) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 35738356211759) (lf 927851479636181032) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389402717) (lf 950362885400789012) (lf 8389402717) (lf 8389402717))) (node (node (lf 44531361898505) (lf 3326247) (lf 8707718983484380266544) (lf 44531361898505)) (node (lf 131404458746027) (lf 684626312492679184) (lf 131404458746027) (lf 131404458746027)) (node (lf 48933166948361) (lf 819750793988456494) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546503) (lf 3408207) (lf 9003074071839315427408) (lf 10671546503)) (node (lf 64325255864371) (lf 1116971880747565072) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967755) (lf 8322285620) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503521126143666995278) (lf 9002803819577788989454) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1597575) (lf 136355885498580) (lf 1062946279820984368) (lf 1597575)) (node (lf 6778363945) (lf 878304192522305566) (lf 6778363945) (lf 6778363945)) (node (lf 34638576115755) (lf 8855364983772758523934) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 918844283468480584) (lf 974871) (lf 974871))) (node (node (lf 10403045515) (lf 8121098337) (lf 8560136018197622521894) (lf 10403045515)) (node (lf 7315365933) (lf 107214866972730) (lf 7315365933) (lf 7315365933)) (node (lf 12819292319) (lf 136347764326440) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 950357389318963242) (lf 942187) (lf 942187))) (node (node (lf 114909770817679) (lf 3195187) (lf 8560136024794692288562) (lf 114909770817679)) (node (lf 26941189333009) (lf 774698305040252944) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107668906181) (lf 900815591307804718) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 9002803816279254106120) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520954912905) (lf 3359067) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 83567179104280) (lf 1499191) (lf 1499191)) (node (lf 62127843434573) (lf 900819989354315830) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 792721505279934484) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1220741) (lf 16577781943) (lf 1062950677867495480) (lf 1220741)) (node (lf 10847144912193109417990) (lf 10939760680) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 105015911276699) (lf 95661806960680) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 1080976068271931468) (lf 5973385241) (lf 5973385241))) (node (node (lf 1679533) (lf 3326217) (lf 8707655929791062081578) (lf 1679533)) (node (lf 34637904994343) (lf 13087244352) (lf 34637904994343) (lf 34637904994343)) (node (lf 1614019) (lf 837764092986343468) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 950362887414054962) (lf 1597603) (lf 1597603))) (node (node (lf 10134659219) (lf 3359035) (lf 7674701319752812838968) (lf 10134659219)) (node (lf 91882494649641645491191848) (lf 819734303461523472) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5302214667) (lf 100059853537332) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 7674701293364533772296) (lf 16040960235) (lf 16040960235))) (node (node (lf 3959644179) (lf 3228009) (lf 3959644179) (lf 3959644179)) (node (lf 105015777091751) (lf 83571205734424) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843385361) (lf 927843783054721082) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 8707655917696434176020) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 13356032135) (lf 9187586568371679461560) (lf 1098986071956291652) (lf 13356032135)) (node (lf 57727112241161) (lf 107214061436974) (lf 57727112241161) (lf 57727112241161)) (node (lf 68723570860085) (lf 1116992771199516712) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007691) (lf 1117009264142909524) (lf 1007691) (lf 1007691))) (node (node (lf 113811198713999) (lf 3408159) (lf 7674647272159237783600) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 113262784905294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8412670170696942895236) (lf 918828890305691692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 9002677715489687502856) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876933) (lf 3522881) (lf 8781587031169715273788) (lf 10268876933)) (node (lf 32439284441139) (lf 8855337954478412857360) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906480331) (lf 109957605818420) (lf 15906480331) (lf 15906480331)) (node (lf 110016824881924623630630956) (lf 801728704132038670) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1548449) (lf 3228021) (lf 1548449) (lf 1548449)) (node (lf 31339772813353) (lf 6420241643651337650206) (lf 31339772813353) (lf 31339772813353)) (node (lf 8855378520966094717072) (lf 1116994970491748410) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132506789224625) (lf 9002857866071852417044) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 155655) (lf 68727597867093) (lf 936842191719497770) (lf 155655)) (node (lf 855771900802187406) (lf 107212048171024) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94300641436780481642561560) (lf 837756396404949022) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8117540287063797563540) (lf 1117009263874179136) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 684626317392527492) (lf 16577847487) (lf 6789203551122010554406) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 107214598307894) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 34638576148511) (lf 1080976068271767592) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 116010423418930) (lf 14832804045) (lf 14832804045))) (node (node (lf 10035389090457605750792) (lf 3260715) (lf 8781695110963702595632) (lf 10035389090457605750792)) (node (lf 131403384938639) (lf 711647910256951312) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135164195684672269221896) (lf 837765194645454894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253401) (lf 3539279) (lf 1253401) (lf 1253401)) (node (lf 3557187605) (lf 83567179005976) (lf 3557187605) (lf 3557187605)) (node (lf 131405666967695) (lf 837769592691966006) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143398363182) (lf 6936804512115580141582) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 1335443) (lf 2023543) (lf 846774597218435122) (lf 1335443)) (node (lf 1315079681447624708) (lf 918841536971112478) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 94905178124558541550600218) (lf 954849990743326750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 954873080487510088) (lf 2023641) (lf 2023641))) (node (node (lf 13624500363) (lf 1729450434685173824) (lf 8707718977986822127654) (lf 13624500363)) (node (lf 130304812884139) (lf 112163272884288) (lf 130304812884139) (lf 130304812884139)) (node (lf 35738356260913) (lf 783720899605282860) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 950367284923760682) (lf 1990885) (lf 1990885))) (node (node (lf 14026940553) (lf 3326259) (lf 8560145031993947045938) (lf 14026940553)) (node (lf 62125695688721) (lf 783705504295010320) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311039013001) (lf 8855364992568851546158) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803273) (lf 9002812823478508863496) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 101715631349897) (lf 3408225) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307680295) (lf 83571205636120) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523123217) (lf 927841585239539766) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 855771900063236116) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1006706695) (lf 66528306077753) (lf 936852087324147772) (lf 1006706695)) (node (lf 1035927981531652258) (lf 94568939520044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 138001260109995) (lf 1116988373152940072) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 1117004866096398412) (lf 5973286937) (lf 5973286937))) (node (node (lf 43431850270727) (lf 3375377) (lf 6936804527508742930474) (lf 43431850270727)) (node (lf 61027123601455) (lf 954873085252239432) (lf 61027123601455) (lf 61027123601455)) (node (lf 46734412161093) (lf 900814488306450476) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1044951124644003900) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 7231979464182001549372) (lf 7748434236364146507923)) (node (lf 91882494649641645356941328) (lf 837748703850086416) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15772278987) (lf 100063880069172) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 8707800026287440527368) (lf 16846282987) (lf 16846282987))) (node (node (lf 1532059) (lf 3195245) (lf 1532059) (lf 1532059)) (node (lf 135802102669479) (lf 927825092565123096) (lf 135802102669479) (lf 135802102669479)) (node (lf 101553901350691461164236816) (lf 1116994970222854202) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161841) (lf 7674647256766074994708) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 13745036271621) (lf 8389615675) (lf 1062977066146562152) (lf 13745036271621)) (node (lf 3825541129) (lf 100066497314868) (lf 3825541129) (lf 3825541129)) (node (lf 68723839311917) (lf 918836583665713192) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 1117024657305698416) (lf 1810643) (lf 1810643))) (node (node (lf 96217938911367) (lf 3522847) (lf 7010591507102250238000) (lf 96217938911367)) (node (lf 97318524510351) (lf 116561319788628) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302181895) (lf 954857687324721196) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 801728703729385480) (lf 1892455) (lf 1892455))) (node (node (lf 954846693886673028) (lf 3227973) (lf 9003056046445689634876) (lf 954846693886673028)) (node (lf 11289920815357093109778) (lf 8855355968876922372112) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 15906513101) (lf 112156629106740) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873069) (lf 936836692953399310) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1810581) (lf 3252619) (lf 1810581) (lf 1810581)) (node (lf 35737953558553) (lf 6715398556030482104350) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728595) (lf 1080973869248479296) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 801732003874881574) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 1106053) (lf 68727329169461) (lf 1098971778305130538) (lf 1106053)) (node (lf 10805829777) (lf 89620398735384) (lf 10805829777) (lf 10805829777)) (node (lf 136351858475160) (lf 927828389891932190) (lf 136351858475160) (lf 136351858475160)) (node (lf 729171) (lf 8322285632) (lf 729171) (lf 729171))) (node (node (lf 900803498022609030) (lf 16510730430) (lf 6936804525309719674918) (lf 900803498022609030)) (node (lf 3288703019) (lf 102265520652346) (lf 3288703019) (lf 3288703019)) (node (lf 11732417495893935505438) (lf 113258019799080) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 778319) (lf 127557510103144) (lf 778319) (lf 778319))) (node (node (lf 9731956873) (lf 3440943) (lf 6936804531906789441586) (lf 9731956873)) (node (lf 8781505959783715618958) (lf 783705503087001616) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 927837185984954414) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 7010528434717234380808) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10330573028832560988180) (lf 3391829) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64325524332597) (lf 6862963498122637312024) (lf 64325524332597) (lf 64325524332597)) (node (lf 1071971074416656582) (lf 927841584031465526) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192058063) (lf 7674692289463813898254) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 73733) (lf 16712130803) (lf 1044932980823097394) (lf 73733)) (node (lf 1315106070263595012) (lf 107212987924510) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 105016045559963) (lf 1080950780309930014) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728663) (lf 1080973870054113352) (lf 1728663) (lf 1728663))) (node (node (lf 1679499) (lf 3285391) (lf 8781713119864653971494) (lf 1679499)) (node (lf 15906250925) (lf 116561319460928) (lf 15906250925) (lf 15906250925)) (node (lf 4362592305) (lf 94562295382060) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 1071972721200316458) (lf 1990887) (lf 1990887))) (node (node (lf 97317584773257) (lf 3522869) (lf 9002947954557074407474) (lf 97317584773257)) (node (lf 35737416605713) (lf 783705508321542160) (lf 35737416605713) (lf 35737416605713)) (node (lf 7969930299079227113608) (lf 8855392014166615818286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425608) (lf 7010609499510527197192) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93694038668630720082395158) (lf 819738703387082776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395977) (lf 954863184882860086) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 1062937482922655764) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 9597689991) (lf 136905775456441) (lf 1098981673909780540) (lf 9597689991)) (node (lf 3288670247) (lf 95668450787374) (lf 3288670247) (lf 3288670247)) (node (lf 9224227824150619963546) (lf 112155286732840) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 113258019946574) (lf 14564368537) (lf 14564368537))) (node (node (lf 43432789794827) (lf 3391763) (lf 7674692304856976687146) (lf 43432789794827)) (node (lf 61026049810471) (lf 109964250021960) (lf 61026049810471) (lf 61026049810471)) (node (lf 117111747322053) (lf 94564442964012) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 1071972722408276028) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182836929063844724740) (lf 3211583) (lf 8781505966376422457404) (lf 10182836929063844724740)) (node (lf 132503030833297) (lf 954842291477413904) (lf 132503030833297) (lf 132503030833297)) (node (lf 59928820162635) (lf 109955995140148) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550627475) (lf 3162479) (lf 12550627475) (lf 12550627475)) (node (lf 135801968418983) (lf 83571205996568) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178595529) (lf 927843784262795322) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 7674674278363839266836) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 40134926082057) (lf 16846315707) (lf 1099009161700474990) (lf 40134926082057)) (node (lf 57728185999369) (lf 109964249595956) (lf 57728185999369) (lf 57728185999369)) (node (lf 11658900734477227950124) (lf 109955995140136) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2056403) (lf 950373879711924232) (lf 2056403) (lf 2056403))) (node (node (lf 6420178585566483398790) (lf 3260709) (lf 9002839867066505691184) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 136350381572192) (lf 131403519221927) (lf 131403519221927)) (node (lf 15503843527) (lf 1080958476891324460) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 882793497022201864) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691192343) (lf 3408201) (lf 8560172060188781084734) (lf 3691192343)) (node (lf 133602945163411) (lf 927820696397660176) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854109071898132676) (lf 113256140750900) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 6567788565847425204238) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 9150368773764572102686) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728707) (lf 954875276826345536) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 882796797167697958) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1597573) (lf 136905641320661) (lf 855780696961564720) (lf 1597573)) (node (lf 1368227) (lf 107212585041944) (lf 1368227) (lf 1368227)) (node (lf 1531963) (lf 1116979577060065310) (lf 1531963) (lf 1531963)) (node (lf 680007) (lf 7600977402648716738632) (lf 680007) (lf 680007))) (node (node (lf 1171595) (lf 8389599297) (lf 8707691956389057855526) (lf 1171595)) (node (lf 7315234859) (lf 102265520914490) (lf 7315234859) (lf 7315234859)) (node (lf 12819325103) (lf 136347495694376) (lf 12819325103) (lf 12819325103)) (node (lf 876645) (lf 950356289538883622) (lf 876645) (lf 876645))) (node (node (lf 88520417992841) (lf 3211569) (lf 9002839868166017318962) (lf 88520417992841)) (node (lf 35737416622125) (lf 927820693310341136) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147913) (lf 1116988373153087534) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 7010555456314998652936) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 101715094462613) (lf 3359063) (lf 101715094462613) (lf 101715094462613)) (node (lf 7852236853) (lf 774702707113295896) (lf 7852236853) (lf 7852236853)) (node (lf 1071970524325265550) (lf 1116992771199598646) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507191861423) (lf 9002857862773317533710) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 565253) (lf 2023667) (lf 846777895753318456) (lf 565253)) (node (lf 10846928735012546469894) (lf 13086752808) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 138001394393267) (lf 94562295316520) (lf 138001394393267) (lf 138001394393267)) (node (lf 1108004269683425430) (lf 9150512914241415659596) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 1679505) (lf 3514795) (lf 6936768498711723900970) (lf 1679505)) (node (lf 26941189349415) (lf 131954482479168) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362543153) (lf 819749694476828716) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 950362887279837232) (lf 1925315) (lf 1925315))) (node (node (lf 7674638256168252850312) (lf 3506487) (lf 8560136028093227171896) (lf 7674638256168252850312)) (node (lf 62126769446953) (lf 79171280076816) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262142083443753096) (lf 95665833902126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 8707709954294892953608) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969822190145161576584) (lf 3228003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091763) (lf 918817891968090136) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395921) (lf 1080963974449463350) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584210993) (lf 6936723450620822208532) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 10134610055) (lf 136904835801273) (lf 1098982773421408318) (lf 10134610055)) (node (lf 31339370061863) (lf 900827139535339566) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738222026805) (lf 136347495333928) (lf 35738222026805) (lf 35738222026805)) (node (lf 761931) (lf 1080980466318442580) (lf 761931) (lf 761931))) (node (node (lf 87420906365063) (lf 3375385) (lf 8707718980185845383210) (lf 87420906365063)) (node (lf 34637770711055) (lf 112163273277516) (lf 34637770711055) (lf 34637770711055)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 827461) (lf 8559928836122088685576) (lf 827461) (lf 827461))) (node (node (lf 10182981059645284720644) (lf 3375425) (lf 8707746011679214305340) (lf 10182981059645284720644)) (node (lf 1080961229026328720) (lf 79173159223312) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12249124504285802504266) (lf 6442975284) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 6936642382528994508814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12684845205) (lf 3342703) (lf 12684845205) (lf 12684845205)) (node (lf 9076653869361651826838) (lf 927828389891735582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579089) (lf 1080966172667281466) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 7231970434992514236436) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 79791760605869319544422404) (lf 8389566573) (lf 6567833615037838524454) (lf 79791760605869319544422404)) (node (lf 10994520702001000833034) (lf 13087014964) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1564735) (lf 131948912050216) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 950362884998135822) (lf 2056347) (lf 2056347))) (node (node (lf 7600842271574581174406) (lf 3211559) (lf 8560136023695180660784) (lf 7600842271574581174406)) (node (lf 105015105904807) (lf 131952335093872) (lf 105015105904807) (lf 105015105904807)) (node (lf 1646665) (lf 95663954493486) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1098966279136378888) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268893319) (lf 3375437) (lf 8781587035567761784900) (lf 10268893319)) (node (lf 1089971177395601554) (lf 1116971880478933008) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100948774286038799349235726) (lf 1117009263874179124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 6936741461720796839950) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777367054) (lf 3383707) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 66524279119913) (lf 954849988058710046) (lf 66524279119913) (lf 66524279119913)) (node (lf 64327135043605) (lf 112158508154944) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 1071947981517602854) (lf 16443662515) (lf 16443662515)))))) (node (node (node (node (node (lf 155653) (lf 2007157) (lf 846770199171924010) (lf 155653)) (node (lf 105014031999119) (lf 107212047908880) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279021593) (lf 819741997895434270) (lf 66524279021593) (lf 66524279021593)) (node (lf 134705007206597) (lf 113258019799104) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 84122371432581) (lf 114852565098911132447113276) (lf 8560081975002093977638) (lf 84122371432581)) (node (lf 102816082665643) (lf 100066497396790) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356211743) (lf 109957605818408) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 116009618112550) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398543) (lf 3162411) (lf 7674728336952530599984) (lf 44533509398543)) (node (lf 131403384971407) (lf 684626314640162832) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729259970569) (lf 819750796135940142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 6936723444023752441864) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282224791) (lf 3440975) (lf 12282224791) (lf 12282224791)) (node (lf 4094074931) (lf 711652310450946072) (lf 4094074931) (lf 4094074931)) (node (lf 114912858300559) (lf 131949717749812) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503521126143666995246) (lf 6789203537927871021070) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1204363) (lf 1117027414004498644) (lf 1071953479075741744) (lf 1204363)) (node (lf 6778429481) (lf 89620801388574) (lf 6778429481) (lf 6778429481)) (node (lf 94902964506261946789871642) (lf 9150512888952648220702) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 103367511432038938879508502) (lf 927851480844189768) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 11476787339) (lf 8121098305) (lf 8707709970787567370278) (lf 11476787339)) (node (lf 11879686315) (lf 109962102112320) (lf 11879686315) (lf 11879686315)) (node (lf 12819226783) (lf 783720896652492844) (lf 12819226783) (lf 12819226783)) (node (lf 13060808272824844976194) (lf 950360687853895722) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 114910844559503) (lf 3227955) (lf 8707709977384637136946) (lf 114910844559503)) (node (lf 62125695688745) (lf 774698307187736592) (lf 62125695688745) (lf 62125695688745)) (node (lf 119310502109321) (lf 918829987938271278) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803301) (lf 6936777487219280986120) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 101715631349909) (lf 3391835) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638441930803) (lf 954846689523826712) (lf 34638441930803) (lf 34638441930803)) (node (lf 44535523155985) (lf 918834385984782390) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 801728704534691860) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1613957) (lf 2039929) (lf 1098979474886524984) (lf 1613957)) (node (lf 100617059360903) (lf 13087244328) (lf 100617059360903) (lf 100617059360903)) (node (lf 138001528610995) (lf 927837185984806952) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288969) (lf 1117004865827766348) (lf 6510288969) (lf 6510288969))) (node (node (lf 918828891648376964) (lf 3162383) (lf 9002803834970951778346) (lf 918828891648376964)) (node (lf 26941189316623) (lf 918844286085726280) (lf 26941189316623) (lf 26941189316623)) (node (lf 1630403) (lf 837764095133827116) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1098994319501459506) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013707411) (lf 3391803) (lf 9002866893062316474424) (lf 12013707411)) (node (lf 91882494582086001678942224) (lf 819734305340571664) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 99740291179273090748661770) (lf 954863182198259764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 8560145008904202862600) (lf 16846266603) (lf 16846266603))) (node (node (lf 1302683) (lf 3309929) (lf 1302683) (lf 1302683)) (node (lf 105015777091735) (lf 900803494800850968) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192721) (lf 954865381221597242) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 9002803822876323872788) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 7305658333200028598407) (lf 1121531562716496056) (lf 1044949473497514064) (lf 7305658333200028598407)) (node (lf 3825606697) (lf 1080971124630487086) (lf 3825606697) (lf 3825606697)) (node (lf 68723570860077) (lf 100063880069160) (lf 68723570860077) (lf 68723570860077)) (node (lf 614427) (lf 1117024657037197408) (lf 614427) (lf 614427))) (node (node (lf 96217938911371) (lf 3440927) (lf 8707664940288851722288) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 116561319559252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412670172895966150788) (lf 927836087681400876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 747685508200841224) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295441557) (lf 3547567) (lf 9002947960054632546364) (lf 14295441557)) (node (lf 11289668611578937106450) (lf 900799098633388048) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 130306155323589) (lf 1117002666804314164) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 828750301896310798) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1810593) (lf 3277173) (lf 1810593) (lf 1810593)) (node (lf 31339772813337) (lf 774706001621647390) (lf 31339772813337) (lf 31339772813337)) (node (lf 1080978823360118928) (lf 927851479636181056) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1085498367919587536) (lf 9002947938064399990804) (lf 1085498367919587536) (lf 1085498367919587536))))) (node (node (node (node (lf 155659) (lf 68727597867061) (lf 1044928582776586282) (lf 155659)) (node (lf 855771900802154638) (lf 1080971122617221136) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 136901614297241) (lf 837756398552432670) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002018649834406036) (lf 116556554731584) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379382255801213173892) (lf 16779231470) (lf 6936777503711955402790) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 1116992774085738550) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 34638576082975) (lf 112158508154920) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810645) (lf 116011094507580) (lf 1810645) (lf 1810645))) (node (node (lf 1225023082331250702) (lf 3309867) (lf 9003056039848619868208) (lf 1225023082331250702)) (node (lf 131404458745999) (lf 711647912404434960) (lf 131404458745999) (lf 131404458745999)) (node (lf 99135754527527676485877768) (lf 837765196524503086) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841))) (node (node (lf 31337759285257) (lf 3244369) (lf 31337759285257) (lf 31337759285257)) (node (lf 7852171315) (lf 83569326489624) (lf 7852171315) (lf 7852171315)) (node (lf 113813078204559) (lf 837769594571014198) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 7674674275065304383502) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1597587) (lf 8121147447) (lf 855781796473192498) (lf 1597587)) (node (lf 1315106070263595048) (lf 89620801650718) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 94905178124557991190806554) (lf 1080950779504492574) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777815) (lf 1080973869248675912) (lf 1777815) (lf 1777815))) (node (node (lf 1187979) (lf 3162371) (lf 7674728331454972461094) (lf 1187979)) (node (lf 15906218155) (lf 113260637044800) (lf 15906218155) (lf 15906218155)) (node (lf 4362592317) (lf 783720901484331052) (lf 4362592317) (lf 4362592317)) (node (lf 1876163) (lf 950373881993625642) (lf 1876163) (lf 1876163))) (node (node (lf 11879587985) (lf 3375413) (lf 8707718984583891894322) (lf 11879587985)) (node (lf 35737416605737) (lf 783705506442493968) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107132035209) (lf 9150512897748741242926) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 6936804508817045258248) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 119307817394313) (lf 3440993) (lf 119307817394313) (lf 119307817394313)) (node (lf 65424633258023) (lf 819738699360550936) (lf 65424633258023) (lf 65424633258023)) (node (lf 62128917192783) (lf 927841587118587958) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211053) (lf 882793497827508244) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 2617319431) (lf 8121032761) (lf 1044938478381236284) (lf 2617319431)) (node (lf 1035923583015338118) (lf 107213927219244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7010609527555859234970) (lf 95665833492520) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901657) (lf 954876379022393422) (lf 8120901657) (lf 8120901657))) (node (node (lf 25840603766799) (lf 3440913) (lf 8707691958588081111082) (lf 25840603766799)) (node (lf 61026184060943) (lf 109964249792584) (lf 61026184060943) (lf 61026184060943)) (node (lf 97926681079912863791333380) (lf 918828887084367916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1062952873400885308) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3244349) (lf 7674701321951836094524) (lf 1220629)) (node (lf 97318524526737) (lf 900799095143661584) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893197963) (lf 102258876825652) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 8781587002582412951560) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671579283) (lf 3244397) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841255) (lf 927825094444171288) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858317001) (lf 102262903406650) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 8707664924895688933396) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 22541666230281) (lf 2056435) (lf 1099005863165591656) (lf 22541666230281)) (node (lf 7046897705) (lf 10939269172) (lf 7046897705) (lf 7046897705)) (node (lf 68723570810925) (lf 927843783054671912) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810635) (lf 116009886015530) (lf 1810635) (lf 1810635))) (node (node (lf 113810124955783) (lf 3178789) (lf 7674674293757002055728) (lf 113810124955783)) (node (lf 131403519221931) (lf 131952334995552) (lf 131403519221931) (lf 131403519221931)) (node (lf 13893181639) (lf 1080958476085887020) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 828750301493657608) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3260741) (lf 8781713131959281877052) (lf 1237015)) (node (lf 11289920815357227327506) (lf 927820694518611984) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 130306960629957) (lf 1117004865827602484) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1044923084010487822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14832607381) (lf 3449251) (lf 14832607381) (lf 14832607381)) (node (lf 31339772715033) (lf 6862972508620426952734) (lf 31339772715033) (lf 31339772715033)) (node (lf 696403) (lf 1117002666804314176) (lf 696403) (lf 696403)) (node (lf 1085498367650955440) (lf 828753601639153702) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1138821) (lf 112434676557187077582389300) (lf 801737501433020464) (lf 1138821)) (node (lf 88521357598865) (lf 107212584779800) (lf 88521357598865) (lf 88521357598865)) (node (lf 136351858475160) (lf 954849988058808350) (lf 136351858475160) (lf 136351858475160)) (node (lf 729159) (lf 1117024657037197376) (lf 729159) (lf 729159))) (node (node (lf 900803498022609028) (lf 137455464202430) (lf 7010591501604692099110) (lf 900803498022609028)) (node (lf 33538393350187) (lf 107214866481210) (lf 33538393350187) (lf 33538393350187)) (node (lf 11732412989545260630046) (lf 116554675683368) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 778271) (lf 129756533358700) (lf 778271) (lf 778271))) (node (node (lf 10805715087) (lf 3457327) (lf 7674674294856513683506) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 79169132494864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 954858784151830574) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 7674611221371986198536) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10330573028832560988168) (lf 3473749) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639445) (lf 774702703086764056) (lf 3825639445) (lf 3825639445)) (node (lf 936862535504150670) (lf 954863182198341686) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192058031) (lf 8560136005003482988558) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630585349) (lf 2040055) (lf 1062947379332612146) (lf 4630585349)) (node (lf 1368103) (lf 10939170856) (lf 1368103) (lf 1368103)) (node (lf 138001528627387) (lf 1116979577328959518) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023623) (lf 1117002667073142856) (lf 2023623) (lf 2023623))) (node (node (lf 1187973) (lf 3318163) (lf 9003074048749571244070) (lf 1187973)) (node (lf 15906349229) (lf 10939531328) (lf 15906349229) (lf 15906349229)) (node (lf 35738222010417) (lf 94564442865708) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 1098994318964588586) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817673) (lf 3359031) (lf 7010609525898806263864) (lf 114909770817673)) (node (lf 62126769446957) (lf 79169132593168) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560226109437932765320) (lf 954858786836348974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465800) (lf 7231970428395444469768) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 7969714099905612644488) (lf 3539297) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730989123407855654) (lf 837753100017549336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418185) (lf 1080963973644025910) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1071944682177413140) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 10134560903) (lf 136905641238745) (lf 1044939577892864062) (lf 10134560903)) (node (lf 3825541159) (lf 878301994572759086) (lf 3825541159) (lf 3825541159)) (node (lf 9224218816401005428890) (lf 113254932578344) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 9150666037728258162766) (lf 16711885001) (lf 16711885001))) (node (node (lf 43433863667727) (lf 3195157) (lf 8560136020396645777450) (lf 43433863667727)) (node (lf 34637770743823) (lf 927853686511222860) (lf 34637770743823) (lf 34637770743823)) (node (lf 125907840344261) (lf 1080958476085624876) (lf 125907840344261) (lf 125907840344261)) (node (lf 893029) (lf 6124958618387998687240) (lf 893029) (lf 893029))) (node (node (lf 10182981044251920580612) (lf 3277119) (lf 9002866895261339729980) (lf 10182981044251920580612)) (node (lf 97318457409680) (lf 79171280175120) (lf 97318457409680) (lf 97318457409680)) (node (lf 59928820162629) (lf 112155286831156) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 720657313769357326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550627467) (lf 3211631) (lf 12550627467) (lf 12550627467)) (node (lf 105015642742935) (lf 1080947481775046680) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858284177) (lf 927843786141843514) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107185) (lf 8707691946493453205524) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 79790579942186610048679940) (lf 16846250171) (lf 6494019617145101828134) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 113260637044788) (lf 1400875) (lf 1400875)) (node (lf 11658900736126696718380) (lf 112155286831144) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1728667) (lf 1098994316682887176) (lf 1728667) (lf 1728667))) (node (node (lf 7600770206283894702214) (lf 3309861) (lf 7010609521500759752752) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 136352529055840) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165191) (lf 1116987273910353964) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 936836692550746120) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 3424585) (lf 8560226103384309628990) (lf 3691241495)) (node (lf 133603213598867) (lf 954842292282884112) (lf 133603213598867) (lf 133603213598867)) (node (lf 1695823) (lf 113258019799092) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 6789149494732342476814) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10551960965571011592206) (lf 3416479) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542169) (lf 783713204902936606) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990867) (lf 112156629106752) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 936839992696242214) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1138823) (lf 136905641205973) (lf 882802294725836848) (lf 1138823)) (node (lf 1400995) (lf 89620399226904) (lf 1400995) (lf 1400995)) (node (lf 34638710399027) (lf 86869740617758) (lf 34638710399027) (lf 34638710399027)) (node (lf 679959) (lf 918844281589432392) (lf 679959) (lf 679959))) (node (node (lf 1269899) (lf 8389533793) (lf 7010609516003201613862) (lf 1269899)) (node (lf 59927477723179) (lf 107214866743354) (lf 59927477723179) (lf 59927477723179)) (node (lf 12819325087) (lf 8322285608) (lf 12819325087) (lf 12819325087)) (node (lf 942181) (lf 950362886608748582) (lf 942181) (lf 942181))) (node (node (lf 97316511015049) (lf 3244337) (lf 7010609522600271380530) (lf 97316511015049)) (node (lf 26941189365777) (lf 79171279978512) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311039013061) (lf 95665833639982) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205353373736) (lf 7674638242969750470664) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 88520954929289) (lf 3408215) (lf 88520954929289) (lf 88520954929289)) (node (lf 64325524299797) (lf 783709904489005080) (lf 64325524299797) (lf 64325524299797)) (node (lf 1712209) (lf 100063880151094) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 8781713106670514438158) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1122437) (lf 16577880247) (lf 855785095008075832) (lf 1122437)) (node (lf 10847144912193109426215) (lf 109962102112296) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 103916399583387) (lf 94564442800168) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 927853681746493516) (lf 1777753) (lf 1777753))) (node (node (lf 13758734481) (lf 3211529) (lf 7010555475006696325162) (lf 13758734481)) (node (lf 34637904994347) (lf 136350381572160) (lf 34637904994347) (lf 34637904994347)) (node (lf 11806208975238779568176) (lf 7822239236948668891180) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 846773493344731184) (lf 1925283) (lf 1925283))) (node (node (lf 1204243) (lf 3178809) (lf 8707709980683172020280) (lf 1204243)) (node (lf 62125695639569) (lf 1116971880478572560) (lf 62125695639569) (lf 62125695639569)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 8781496930589865377800) (lf 7315742763) (lf 7315742763))) (node (node (lf 7969822190145161560200) (lf 3342691) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101717107957927) (lf 83569326686232) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418129) (lf 1116992771468492854) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 6789167512429386874900) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11208351879) (lf 1121531563521933528) (lf 936856485370658884) (lf 11208351879)) (node (lf 26940786663433) (lf 918829992434565166) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738222026797) (lf 8321925160) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007709) (lf 1117009263874277460) (lf 1007709) (lf 1007709))) (node (node (lf 113809185431687) (lf 3408153) (lf 9003083058147849257002) (lf 113809185431687)) (node (lf 61027123585063) (lf 113260637192270) (lf 61027123585063) (lf 61027123585063)) (node (lf 8412670172896167502018) (lf 900814489917128748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 720657313366704136) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268876947) (lf 3408193) (lf 8781532987974186729532) (lf 10268876947)) (node (lf 131953275027600) (lf 7527172381168909221904) (lf 131953275027600) (lf 131953275027600)) (node (lf 14027432139) (lf 131948912050228) (lf 14027432139) (lf 14027432139)) (node (lf 62129722466349) (lf 747685508603494414) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1548443) (lf 3482023) (lf 1548443) (lf 1548443)) (node (lf 9076653868811560468630) (lf 86867861372958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 1116994970223116346) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 7674692292762348781588) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 79791760605869320014209030) (lf 8389566525) (lf 6789194543922755797030) (lf 79791760605869320014209030)) (node (lf 10994736881380318609451) (lf 131954482479156) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 35738356244535) (lf 136347495432232) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020867216195738) (lf 116009215361044) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 7600842271574514024582) (lf 3227943) (lf 8707709976285125509168) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 131954482577520) (lf 96218744414351) (lf 96218744414351)) (node (lf 40136939708425) (lf 1080959575597154350) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 6272640657369000624136) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282175639) (lf 3391821) (lf 8707908152260916215888) (lf 12282175639)) (node (lf 1089973376418857106) (lf 79173159485456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929465358) (lf 116556554731572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994217999302828) (lf 6789194530728616263694) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86441664369572064459407374) (lf 3244417) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279119897) (lf 86867861471262) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632900) (lf 954876376337989696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846348531) (lf 1098969579281874982) (lf 16846348531) (lf 16846348531)))))) (node (node (node (node (node (lf 548869) (lf 68727329415221) (lf 855777398426681386) (lf 548869)) (node (lf 720663361889681550) (lf 918823943845543952) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 94298575369917379513745432) (lf 819742000042917918) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 134704470204565) (lf 116554675683392) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110511187370117) (lf 16846348479) (lf 8707655927592038826022) (lf 110511187370117)) (node (lf 6862972516324592599178) (lf 107214598045750) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356146207) (lf 109959484866600) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 116009886548010) (lf 8389369941) (lf 8389369941))) (node (node (lf 44533509398537) (lf 3195179) (lf 8560226095687728234544) (lf 44533509398537)) (node (lf 105015105872015) (lf 684626316519211024) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729796874249) (lf 819750798014988334) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7010510420318724866056) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282159239) (lf 3457359) (lf 12282159239) (lf 12282159239)) (node (lf 33538661834773) (lf 83566373699608) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967751) (lf 136347764326452) (lf 131405666967751) (lf 131405666967751)) (node (lf 110620845065368920025317422) (lf 6936777490517815869454) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1335435) (lf 134706416615636) (lf 1098975076840013872) (lf 1335435)) (node (lf 3557138437) (lf 107212987432990) (lf 3557138437) (lf 3557138437)) (node (lf 94905178124558541550665770) (lf 927828392979054622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777875) (lf 8855365006862502707272) (lf 1777875) (lf 1777875))) (node (node (lf 13624270987) (lf 8120967233) (lf 8781496947082539794470) (lf 13624270987)) (node (lf 130304007577771) (lf 109964249595968) (lf 130304007577771) (lf 130304007577771)) (node (lf 860289795624386718) (lf 6862972516317008347180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892581) (lf 950362886877184042) (lf 1892581) (lf 1892581))) (node (node (lf 10805715081) (lf 3277107) (lf 9002857882564526833714) (lf 10805715081)) (node (lf 35737416622097) (lf 8855211853688846254096) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595131529) (lf 8855355985369596788782) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 7674647250169005228040) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 101715094446217) (lf 3318163) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772796967) (lf 83569326587928) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412361) (lf 9150503894947532996662) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 828750302298963988) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 13221666949) (lf 8121131113) (lf 855787294031331388) (lf 13221666949)) (node (lf 127005338427527) (lf 94568939257900) (lf 127005338427527) (lf 127005338427527)) (node (lf 105015911211163) (lf 95663954444328) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 112158508318796) (lf 8120967257) (lf 8120967257))) (node (node (lf 1171471) (lf 3211535) (lf 6789203553321033809962) (lf 1171471)) (node (lf 61026184060967) (lf 918844288233209928) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663171) (lf 9150422824656682041388) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 936849883133509688) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3440955) (lf 8707800052675719594040) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 837748699823554576) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13893214411) (lf 100062001020980) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 7674728314962298044424) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269907) (lf 3342697) (lf 1269907) (lf 1269907)) (node (lf 135802505339063) (lf 900803496679899160) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901283135817486237712) (lf 102261024358458) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194609) (lf 6789203541226405904404) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1122313) (lf 1121530463204868280) (lf 1062963872007028816) (lf 1122313)) (node (lf 3288670217) (lf 95668451377198) (lf 3288670217) (lf 3288670217)) (node (lf 35738221977645) (lf 102258876825640) (lf 35738221977645) (lf 35738221977645)) (node (lf 1007643) (lf 131949717749856) (lf 1007643) (lf 1007643))) (node (node (lf 113810124955787) (lf 3473695) (lf 9002812845468741419056) (lf 113810124955787)) (node (lf 97318524510375) (lf 1080980471888609364) (lf 97318524510375) (lf 97318524510375)) (node (lf 1630279) (lf 927836089560449068) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 765699906710355976) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235077) (lf 3178821) (lf 8707908141265799938108) (lf 117108257235077)) (node (lf 11289920815357227335731) (lf 7600977371862391160848) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14027432133) (lf 109959484866612) (lf 14027432133) (lf 14027432133)) (node (lf 110016824868412175078228012) (lf 846764700405825550) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14832607393) (lf 3309941) (lf 14832607393) (lf 14832607393)) (node (lf 66524279136309) (lf 774706003769131038) (lf 66524279136309) (lf 66524279136309)) (node (lf 1080978823360086160) (lf 954873077803057216) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587504) (lf 765703206855852070) (lf 1085498367919587504) (lf 1085498367919587504))))) (node (node (node (node (lf 548883) (lf 66528305913909) (lf 1062942981286101034) (lf 548883)) (node (lf 855771350710796430) (lf 89619862355984) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416630936) (lf 837756400431480862) (lf 12416630936) (lf 12416630936)) (node (lf 9002984002601856041108) (lf 131948912312384) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 900799099506311300) (lf 16779231422) (lf 7010564480006927826982) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 100066497888310) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 34638307647519) (lf 113256140750888) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810637) (lf 116011228725310) (lf 1810637) (lf 1810637))) (node (node (lf 10035389090457605750792) (lf 3326251) (lf 8781713125362212110384) (lf 10035389090457605750792)) (node (lf 8781505959783715651750) (lf 9150296708473952649232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 99135754527527676485861384) (lf 900815587818078254) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 6494019600652427411464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10330428896601853558792) (lf 3293521) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64324987412501) (lf 1116976278524985368) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717199) (lf 900819985864589366) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090799) (lf 7010609502809062080526) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 7158066364012550996100) (lf 7986896951) (lf 882803394237464626) (lf 7158066364012550996100)) (node (lf 1315106069726691332) (lf 107212987695134) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 105016045559987) (lf 1116979577060327454) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 1117002666804510792) (lf 1728711) (lf 1728711))) (node (node (lf 11611021451) (lf 3187075) (lf 8560226090190170095654) (lf 11611021451)) (node (lf 12685025453) (lf 113262784528448) (lf 12685025453) (lf 12685025453)) (node (lf 35738356228145) (lf 819749693805723692) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 1044951123436044330) (lf 1876131) (lf 1876131))) (node (node (lf 14027071633) (lf 3391797) (lf 9002866889763781591090) (lf 14027071633)) (node (lf 26941055115281) (lf 8855220860888101011472) (lf 26941055115281) (lf 26941055115281)) (node (lf 128107668906121) (lf 927837189072076846) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465828) (lf 7674674271766769500168) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 119309428072601) (lf 3473761) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638307581975) (lf 819738701508034584) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750412305) (lf 954863183003811894) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946257) (lf 936836693356052500) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2617368583) (lf 136905775554793) (lf 1062952876890751036) (lf 2617368583)) (node (lf 1035927981061849222) (lf 94568939749420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9224227824150620029098) (lf 102258474123304) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 1080977167783559246) (lf 14564368585) (lf 14564368585))) (node (node (lf 43432789811215) (lf 3457297) (lf 7010609518202224869418) (lf 43432789811215)) (node (lf 34637770743847) (lf 1080973874818842696) (lf 34637770743847) (lf 34637770743847)) (node (lf 97926681115941660810297348) (lf 927836086473326636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 860261) (lf 1062965523153518652) (lf 860261) (lf 860261))) (node (node (lf 46730922074117) (lf 3277117) (lf 8560145037491505184828) (lf 46730922074117)) (node (lf 132503030849709) (lf 918813493921579024) (lf 132503030849709) (lf 132503030849709)) (node (lf 8634004080183119200394) (lf 102261024309300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 9002947931467330224136) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671579275) (lf 3309933) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841239) (lf 954846690329395224) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595533) (lf 900822188377571386) (lf 132505178595533) (lf 132505178595533)) (node (lf 7583965233) (lf 9002812830075578630164) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 40133852274697) (lf 2056427) (lf 1071986464424575084) (lf 40133852274697)) (node (lf 7046766601) (lf 13086752820) (lf 7046766601) (lf 7046766601)) (node (lf 11658630518499585720364) (lf 102261024309288) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2056413) (lf 950352988990685192) (lf 2056413) (lf 2056413))) (node (node (lf 113811198697607) (lf 3195173) (lf 8560118009296671146032) (lf 113811198697607)) (node (lf 105015240155303) (lf 131948912312387) (lf 105015240155303) (lf 105015240155303)) (node (lf 15503794375) (lf 1116987273641721900) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 846764700003172360) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080579607) (lf 3293509) (lf 9003074060844199149628) (lf 2080579607)) (node (lf 102816619585683) (lf 8855364976076177129488) (lf 102816619585683) (lf 102816619585683)) (node (lf 15906480325) (lf 112158508154932) (lf 15906480325) (lf 15906480325)) (node (lf 132507057823917) (lf 1062937482520002574) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1810621) (lf 3187075) (lf 1810621) (lf 1810621)) (node (lf 66524279136297) (lf 783713200876404766) (lf 66524279136297) (lf 66524279136297)) (node (lf 679955) (lf 109959484866624) (lf 679955) (lf 679955)) (node (lf 1085497268139327664) (lf 846768000148668454) (lf 1085497268139327664) (lf 1085497268139327664))))) (node (node (node (node (lf 1204357) (lf 112434528969722038816768052) (lf 828759099197292592) (lf 1204357)) (node (lf 10805780625) (lf 900827138058944536) (lf 10805780625) (lf 10805780625)) (node (lf 136351858475160) (lf 86867861569566) (lf 136351858475160) (lf 136351858475160)) (node (lf 974937) (lf 131949717749824) (lf 974937) (lf 974937))) (node (node (lf 1138699) (lf 8389599345) (lf 7674674288259443916838) (lf 1138699)) (node (lf 59926672416811) (lf 900827140340645946) (lf 59926672416811) (lf 59926672416811)) (node (lf 105015911309471) (lf 116556554731560) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 134154579869812) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11879456911) (lf 3506479) (lf 8707691962986127622194) (lf 11879456911)) (node (lf 1450033) (lf 900799095143464976) (lf 1450033) (lf 1450033)) (node (lf 128107132035271) (lf 95663954591790) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 6789194527430081380360) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10330573028832560971784) (lf 3490133) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7852204085) (lf 7379472332187444281368) (lf 7852204085) (lf 7852204085)) (node (lf 1071971074416656526) (lf 100062001102902) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194319) (lf 8707709957593427836942) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 172037) (lf 16712130791) (lf 1071954578587369522) (lf 172037)) (node (lf 30239724216359) (lf 100066497314856) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399648939) (lf 94561490010152) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 927853679867445324) (lf 1630359) (lf 1630359))) (node (node (lf 11611021445) (lf 3326211) (lf 9003083055948826001446) (lf 11611021445)) (node (lf 1062952877965025450) (lf 13087014976) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 4362575929) (lf 94566321913900) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 950360688256548912) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559497) (lf 3408183) (lf 7231970454783723536440) (lf 114910844559497)) (node (lf 62125695672337) (lf 900799095143563280) (lf 62125695672337) (lf 62125695672337)) (node (lf 8560262138234951729288) (lf 1080959575597514798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621449416) (lf 7674692286165279014920) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7969822190145161576596) (lf 3162467) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 837753101896597528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535388905489) (lf 1116992771199860790) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 1098966279941685268) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 11208302727) (lf 136905641238713) (lf 1062953976402378814) (lf 11208302727)) (node (lf 2751782921) (lf 95668450885678) (lf 2751782921) (lf 2751782921)) (node (lf 9224227823600260169882) (lf 116553870114856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 1080977168588996686) (lf 14564270233) (lf 14564270233))) (node (node (lf 81605370723237347941498886) (lf 3277077) (lf 8707709972986590625834) (lf 81605370723237347941498886)) (node (lf 61027123585067) (lf 112161125564492) (lf 61027123585067) (lf 61027123585067)) (node (lf 117111478853765) (lf 1116987273641459756) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 6936615357632695353352) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3326271) (lf 7674728343549600366652) (lf 83418980840614172431630340)) (node (lf 131953275027628) (lf 1080943082922835984) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827939109294114947140) (lf 113254932676660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 6124985643284297842702) (lf 1941613) (lf 1941613))) (node (node (lf 1319067) (lf 3244399) (lf 1319067) (lf 1319067)) (node (lf 9076653869361651925142) (lf 1116976278794076184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178595473) (lf 954865382027067450) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 9002839851673342902292) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 79791760533807327459983364) (lf 8389615725) (lf 6936741474914936373286) (lf 79791760533807327459983364)) (node (lf 32438747488267) (lf 113262784528436) (lf 32438747488267) (lf 32438747488267)) (node (lf 12685107373) (lf 113254932676648) (lf 12685107373) (lf 12685107373)) (node (lf 2056395) (lf 950350790370050062) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 3326245) (lf 7231970450385677025328) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 10939760736) (lf 131404458762415) (lf 131404458762415)) (node (lf 15503777927) (lf 837765192095268910) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1044923083607834632) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268893331) (lf 3457353) (lf 9002947961154144174142) (lf 10268893331)) (node (lf 837769598262853778) (lf 954842294161932304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 61028331806735) (lf 116554675683380) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 6936723447322287325198) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10551960982613777399830) (lf 3506557) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524816023605) (lf 837756396002246686) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728659) (lf 1080976068271767616) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 1044926383753330726) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1204359) (lf 1117027414004498644) (lf 936845490254381104) (lf 1204359)) (node (lf 1466531) (lf 107212585271320) (lf 1466531) (lf 1466531)) (node (lf 34638710399019) (lf 900806795214782494) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 8855355999663247949896) (lf 974919) (lf 974919))) (node (node (lf 1400971) (lf 8389533761) (lf 7231970444888118886438) (lf 1400971)) (node (lf 4094042157) (lf 1080971125435793466) (lf 4094042157) (lf 4094042157)) (node (lf 105015642808479) (lf 1117024657037197352) (lf 105015642808479) (lf 105015642808479)) (node (lf 876647) (lf 1062965521677123622) (lf 876647) (lf 876647))) (node (node (lf 114908697059465) (lf 3326257) (lf 7231970451485188653106) (lf 114908697059465)) (node (lf 62125695688749) (lf 1080943082922639376) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035269) (lf 8855337970971087274030) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 8560081958509419560968) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 101715631349911) (lf 3424599) (lf 101715631349911) (lf 101715631349911)) (node (lf 7852171285) (lf 8855220865286147522584) (lf 7852171285) (lf 7852171285)) (node (lf 44535523156041) (lf 900819987475267638) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943791) (lf 747685509006147604) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 2023655) (lf 936849888300892216) (lf 10000343173)) (node (lf 10847144907794660253702) (lf 10939531304) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 138001394393259) (lf 94566321848360) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 954875277631717452) (lf 6510288981) (lf 6510288981))) (node (node (lf 1417349) (lf 3227913) (lf 7674638261661448142890) (lf 1417349)) (node (lf 26941189349391) (lf 136352529055808) (lf 26941189349391) (lf 26941189349391)) (node (lf 565315) (lf 819749696624312364) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1062965522348212272) (lf 1990851) (lf 1990851))) (node (node (lf 3422724115) (lf 3211577) (lf 8781496956978144444472) (lf 3422724115)) (node (lf 62126769446929) (lf 79173159125008) (lf 62126769446929) (lf 62126769446929)) (node (lf 5302231115) (lf 1080959576402952238) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 9002857859474782650376) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269787) (lf 3178857) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 1080947480969347096) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192777) (lf 900822184887844922) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 6567833605142233874452) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 13355835527) (lf 1121531563521933496) (lf 1044942876427747396) (lf 13355835527)) (node (lf 57727649128487) (lf 918841538044854318) (lf 57727649128487) (lf 57727649128487)) (node (lf 68723839311931) (lf 100059853537320) (lf 68723839311931) (lf 68723839311931)) (node (lf 761883) (lf 116556554829908) (lf 761883) (lf 761883))) (node (node (lf 96217938927759) (lf 3424537) (lf 6789203556619568693296) (lf 96217938927759)) (node (lf 61026049777679) (lf 113262784675918) (lf 61026049777679) (lf 61026049777679)) (node (lf 7822338331541218279556) (lf 900814491796176940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 6936642379230459625480) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3440961) (lf 8560226102284798001212) (lf 117108257235091)) (node (lf 131953275011216) (lf 7600959357463881646096) (lf 131953275011216) (lf 131953275011216)) (node (lf 130305886871749) (lf 136347495432244) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 765699907113009166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1319061) (lf 3391859) (lf 1319061) (lf 1319061)) (node (lf 1515577) (lf 1080950779504033822) (lf 1515577) (lf 1515577)) (node (lf 1080978823360118984) (lf 102262903668794) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057856689) (lf 8560136008302017871892) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 79791760605869320014209028) (lf 8389500989) (lf 6936768496512700645414) (lf 79791760605869320014209028)) (node (lf 10994736874783114616842) (lf 136352529055796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 35738356244527) (lf 8322023464) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 950352989795991572) (lf 6510321749) (lf 6510321749))) (node (node (lf 1187857) (lf 3260711) (lf 8781496952580097933360) (lf 1187857)) (node (lf 131403384971431) (lf 136350381604984) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874309) (lf 95665833541678) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 6494001586253917896712) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671546515) (lf 3457357) (lf 8781695128555888640080) (lf 10671546515)) (node (lf 8929061901273685835922) (lf 9150666003643397701648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 131948912312372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 6936768483318561112078) (lf 1957999) (lf 1957999))) (node (node (lf 88521357582479) (lf 89619861667856) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953443865) (lf 1116979577059967006) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762089264516544363790356) (lf 113256140750912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 792727003643379754) (lf 16577880243) (lf 16577880243)))))))
set_option maxRecDepth 524288 in
private def p38780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110421b8f431e6e12ac1cd822d11e227ac4a69262989f241447c827d04f61a7c004823e8f8724147848f1d043e009400b802d027a05240a381451dc200dc627929b06f21aac35c87f110021ffc3fd8f4f0db20e7c11888f111e627ac4ec89cd11ae279494f9243051a48d479b82ab1e961f0c43d88188f871b6473985f90bf63d1c27184e50a2615447a487c30ec948d61cf86d925423d2c44192350ecd4a861cf80371ce605642fc85fb1e8e157c2725243806e0e7c36c823111e6276446b890511f23c7478a926f04fa09fc37a800901323d3411d8ed925424a8c15b924302b14a8e01b839f0db208c447889eb139a0ad47a587c710f64682950cca5061a3d0c23e8cb2a53f0a44149828d1e294a6e94d929d853e0a4c8ec529b88363b8401b827d1e2a110421b8f431e6e2d9c25592990455313e0a28ee1006e241447c8f091e3a1a6c34f823d047e00240278ed9189e106c9498f15088210dc7a18f3716ce0a7c2558231253323c44f5894d08dd4a4e149827a989f1ce40a28ee1004a087c1bc87fb1e9e0e7c9498f4b1882313c94a8f150e7e3d341868f4308fa3142949c7390e7a4a4c94bc28f1e294a56156828ca5271cf439d8f15060a3d32948c3a3077a3c24129823ca51f007c1bb528d877e051c1bd528b8a2618ec37e8732a513215c41052878c9e18ea942c8571e5d4a0e36f8730a5030ef420843d18dfe086c73982330d8e1b5436c86db1e963d3c7a387fb09861b143b5872f0e62213c28983d100c2093a93fc607105149de93b8f46a4fb018c127527b877a086c3fd885106f6007c0a3824f24f31c2431d527787160e347708f4f24eb011c8dd527384363cdc5b3838507363c9c7a783bd13d31fec8c248b9909a3cba433c8b913d1217e42f862b10cd270e48e81d593d6270a0e9c1d503a600ba938c7cb068549be47c8905047e49b6004827ea4d71eec1a152699e9a0c3476c5267921248648e652658e7e3d32457c905115e252c23748ad915a0042931c87d08e149861658342a4bf1d243ba5253857249440278f4324a608fa92ec7fb1e9d496e1008ef4a4af495c7a752599e96495e4418472a4ab0ae411e823f0756013c7a183011db1494e37a83031e99494615c83a9047a08ec37a804f1e9a0c1476c524f8f6e1c52926c7510cf9492e4f589cca49348341a45247a4261dea922c1e31de9490e2fc85fb1e8e4906261923f8ade13922b6c4bf0dae17ec268455f8ada157c33e523d93de248291dc81902b2279e45a89e6a47324944f58908a46b20642a89234a46f0c247a15217a42e106291ac5f90bf613947a3523389861392918c0630c7548be37c8730a45b1be4397522b92da22c64ec89e488eb22c44a68474916704fc3f9896712da22bc459892111ae27941b4881707e2055a914c9f11235489e7a68ed9244b02948d452238dfe3d22910c14523cd487e45c89d0a43b27bc47c521b847e013c76c5219916223f24dec6a5117226f290bc1a51de91646262805f0b221c0c27c51d9a3b23c5290ac73d04f9484e3a287470cf9484678a8f1d238a0af41e68f4283db07b433e520f8686483647c89ef123147f621b91fca4171fec410520991f6481e4f88906a40b04fc1b251d3859e474c78a52039166249a900c1cb08a1474e15c82dd05b6474a8ffc6b90ee947f63a4828c916b22d446c51fb93de24128fcc8fb13e2248a8fbc12d1de947d60f48f36a3e7077c77a51f1803a0a2a8f7c01f09e205ac32b8538a3db193c8f5c68d0c1947a64f5896aa3cf1fec1be51e585d20a1a8f1c9cd23c327ac47851df80ba09328eec6d5006e08ca8edc75301560a328ecc4371e6d475e7708b6707163c9c21b8478a3ab22c44dd86a4a3a73b647a680a50e9e0a2a8e8c2b50ef31de4354877ca39f0ac43ba51cd809e0b4411f4e39819e380a713c6b10ee5386e46580fb93f6238207cc0f9003a03ea5b3cf3707323b825afcb5f1c722d9c2da859f16dd2d7e70d8b6716c6168c5af4e1b9c36387c2d28e269c3716f42d88e1aa3973cdc25b8f2e9e37087c0e381cb06f938e62e185b70b5638e25b3cb6716d616a45ae4f13809a1bcc11f4efd9e363bf478782c31e253c6e78d8f07057a3bfa78dc2cf05763c6a8e4c0ab0cf9471e0528749051d25de4ee8976a38b3c2478e82bb1e291cde06d85228e6b1cdc35387349dc70e341c58ee28a47071410345138a46144c31d51c38e9e1e9a8e0c75105151ff631d867d0ffa21bc362487590ea21cc36251bfa33e083c8dec1cf005d14ee37982408a6b14ec3148534a377130c30386e709c946e63a6874b0cf946de0e381c9005d46d632b81baa36726ac38ec9f513251c6e38e86990e35262629f8558910f18ec443867c917722ec4c451b189da151c2e68594a35f13b42cc51ad90e222428d5c87110020df28d4c74f051d469e0ca91a591c227ec46d51a3881a19640dd41bd850e0a2c0e587510ea619f20d9c1bd0c5a06ca227c43d01520a32226c44f0cf611328d0c73d0ec5467e0bf81cd041d467619390eaa3370c2c128519983a208228cbc3e108fa46561b183b6a3270d8c22d83a0a3231ed43d79166a31f10440db518d838a08228c5c47d06c644a25d8cbb12316366c1f28d5e97632f045d883e11751462e1fa83eb1a9146267a68f4b0f623c7204ec09d014219f28c3c2d7083e09f28c2c14506f5) (ReplayFast.packedGroup 6 0x23c44f5894d244a3c5421b84411e6e3d0c44184ad08e1489647889eb139a23b44f7890506ea3d2c0a492c31e9e1b64272841b0956087c39e921505020ae491280991e863b6421781171e6e0d6c44187a923414b068fd88ec86eb139496081cb06e94b0e10f87fb06f5489616a82cf244a3b6402e8f08a583052410f880106f50dd6739857106e925be4d3896ea57f0bac145437589560acc1ba52bd843e0e6c92e837aa5171dcc371887d1e9d4a2636e8772a4f74874476526385720bdc932827ca4af0bbc1ab48d98d9e2362239c23311e227ac4a6847291b308cc117927325750dd60a4821f06f61aac35c877a8293009400b814906ea4adc14884e50956087c739829905463c547a5844b0e920a2c2b880c506a21de22b8c5630ae219f21bac1451dc213941ba813d24c62d9c92b8f4b24f63d3c37180371042209c42b85f91e92056436788d90466269c47a527b806e1b6495e5257828a498c5b38f371dc2139420d91dd11e227ac4a69257028a498c5b38ee123ba23c44f5894d139a3cdc09e927b2512062c20a5289a3ba23cc4ec88d7006e054a93dc6d509ca106c42b8f490f7e21fc23891a1095a3c542208f42a4c70514770803709ca0dd40a4801f083612ac10f8e73251210dc217843b1e2a3d0c9129263073e3d3c9458f4b242a24244f588f1045e104442b88591e9249ec95dc2591e114a2e15886e31042209c42c868d0c1619f42af87470ef5498e11988ed13de241490a827d04f63d2c39f809905623d3476c82f91949489615c82cf04923c224f2c8572515139695d821f257e0e8c1dd83bd1e863c2427289e524c63d2436786f304b208bc47689ef11f2090411e804f05720b3c16e8ed91e2a48947a65263a57e0f041df821f1ce6498c7a787fb23ce215c36f81452517209420c868d0ca64a2c305526389ca0e6c95449e5843e00dc770814503d2479c79b839b1e9d139695f83bd1e120eec7a183c1077e0e8c95d84ab043e39cc272837d23ce1aac35f88011e9e1b644f28233045a00c401d803704b23d1c7708f490a2607ac0ec84e12437158433e49e58d7223b44f788f913ca3d2437982590a7608f402782b9059e3b6478a80a5051d279647989d913ca23c44f589cd11da27bc4e986d90fe21acc35592631e6e486c3978845102a21ec23c82b11e95486e3d487d90fbe3d347a586f50e760b743c244e5a57e0ef478483bb1e860f041df83a3257612ac00b802d027a05141b98ee1006e13947a7921b104e17e40ac88d713b223cc9448232a4371aa436386df04663d2447686f304b227bc47c921a89cb00dc10f86d9046623b447989ef13b223e446b81590bf217ec7a384e50d521b847a486f304b2486e90d823d059e3c52272ce7309ca138c2898f490de6096411e80c323a54afe95d821f06f20ddc3fd813d028a3d3c77086d9006e0e7c95ec23311e6276446b81530316103a95dc21f09564ae69598f1505324ade9228f36a5670a4495984791e6d4ace15192b2a56b0a641518f1525673d2c04f874925554ac61758f4d1db21bd4957c04f04854ab6167841f04fa09ec34f80090485486e10f921b051e0094052837f1db20e8c0278240a4370ae4175921aa5570a9414652438f56490a951c4f1005d498e3f886b30d561b64931872f108a21f440a52638db21ea43ec87df1e9a3d2c44192428f8712fc2fd84ce89573c7425582531e120ef410f82691e921bfc127806100c6007c739837b0d561ffc31d885b082a195c39944ab9e3a087c3e183bd2546106c2558f1524c6093c35987050dfe3d347a486cf255d498e20d805d255a3b643fd92631e9d12ae78e87c325464aac15c82ff05f610dc7a68f431e6e0a7c3dd84aaa5570ef410f92ab255a0922957c21f05260b0439f827d121227ac478822f006e461477052ad877a087c00f837aa5570ef410f86b30495498e36c82bf0526026413d890913d623c4931822d25533cdc1cf928ca51f4a3c12852a7843e1ac435c8251254b007c1bf52a38f860ef410f92a5251e4a8a952c7c3077a087c3598378a46f026491b52a38f860ef410f824ea5433d347a191878e7e461a255d26309564a7e4779229068548de14f827f25261cfc20f92371e994a5e10f82b9252e4a7600e802504a21acc1bf52978572087c94e8251003e01741bf8ed90d720afc94b529d85721ac4382828f1e9a0b0478a47c39e3a087c78487c305720b148e282c705863b647a68f43014a1d3c220828e8f873c743e189ef11da498c79b91fd25124a44117529b828a087c8c2837d0746106c21b823b1e2a23ec903827aa5131b647a787fb251147f610f829105260a8478a8f4b013e47f2944c6c70d9e4a247a45291806e4a360f48ee0a4c7087c22c829f246a3d3c3fd928d24c63d2c36a822d045e2d9c018803b230a05147a386e70c0e05ac41281df2345498e10f87fb251a39cc371923f045608bc5b386db0d9e46147a38f490782130c02386070a26138a91fc6e3006200ec01b8f471dc2130c303923ea46b1b641cd822c8f873c2478e92350f85490e39d8762a46b254448288f9043e0e8c94883bb04761a7c37a8f430012013c7a68ed9246a09fc78a874f060a0294147841b086e3cdc2558490a46b087c148829f05263cdc78a809f086e0c1414347c39e123c7410f87c306ee0dec3fd8f4f253a1b6420d8c4f1e2a)) (q (ReplayFast.packedGroup 6 0x102479b92b5127e3c541708c3987a20524797821f04aa09b47848f490dfe46fa49fc21f256a052479784a907a239cc20f8c3904aa09b47848f490dfe22bc76c82d5013209ec48389f112a624fc1d18490927f30e410f8cb9049e0fbc00f806300c2331c1bf86590ffe18ea45cc7051db2017412842e1a46a23b447789ef13e223e449f82e088133d0c1e881491e5e10247a588b91e122f8c1368f490fbe1b7437f8731194e085c1af4ca7843e06cc8da814502fa0dda5f1c1491e5e12c48e58c50927b1f7c36e86ff0e5d22e60c591cb07a20524797821f04aa0ea48e98be3127a25044f789d911f223cc11e823b0d3200041184409a3963d0c1e881491e5e087c36a84091e92488445c893d128227bc4ec88f911e608b41188ca700023c241d491d3047548868e583d102923cbc10f82551e121bfc4578ed9194e46fc78a873d01320b5413f890913d623c48ee928ca37f0b9c143801d0499329e14d8f1505ce027c14348b99e8610247a488b90daa062c8e58f4302923cbc10f822d11da27bc47c890505c23c5439e8be307460ea478486ff115e092c76c82b925352f8e258840685c3062c8e58f4307a20524797821f09560a1c144801d002a009401480a50d721d3c1bf8ed91e9a0e8c0be82e1080e46fc653848117c522e636a91cb07a20524797821f05363c5404f8287095623e44f788ed252208c2204c18b23960f440a48f2f043e09b4910829b1e2a027c14384ab05ce23e478489ef075224f445c8408a4430524797826d0daa062c8e583d1045a23b447789ef13e223e4482893f1172102c204848308fa329c90a84ab1e2922e60a488b8a39705248e58f2e87a30abc1e851cb872a0e5c770894b1e9d3bd610f83cd0dfe0bbc125494b843e48821e8c3d1054a3c52424c73f24dd0f461488f3702923cbc1c8894b1e12095491a88ef13e224fc1e8818b1dea0b4c7a68391096e102c4228849109a3d3c7a486df0df21f643974ef59e5e09541488f370722489495e8ed905ea472c621494b82923cbc79b83910522087c77a826d1e921bfc45792a91db23d0c04c82d50952107c13d890513de252c23882b310fe3d2a77ac1491e5e0e441e8818b052248d447688ef13de27c4482893f1dea220c17782f32541220e10f88830496007c02e86b30e0a0dfc76c8f4d0836026439f82d905054b167a68ed9257f1cfc16c929b813209fa92ec21f06ed3bd60a48f2f07220e8c1e6840709523d0a1e8c291054a3c5477a8f0907a2017417882af11063cda911c05d1107220c0a48f2f072248d447689ef120a087c12682490e0a0f3495048af85e21bfc8ef488382923cbc10f826d244609321e8cef51e120a9478a8ed907a20b5416c88af1e850f461528f1501323bd4784829102923cbc1578f3707220f44441923511da27bc482827f0e7e22be7a687052551220e1488f43083e09ec48489eb11e208b436a82b31e950f460a48f2f055e3cdc1c88ef51e1222bc1528f150522087c1368f490dfe4aa47a184a9083e09ec484890513d627bc478894b07a211c401d82b31e8e3d2c26186e1110649743624ef5854a3c5414881491e5e09549128ef51db20264168804f257a0e541cb83911dc23d3c79b87fb25354af602782d1257a08fc34c869f045a4b0495852bd91f223ec4f789f111da241c116869b2561489612a82911e860ea41578f37072248944f788ed246b08b491a822b0daa3d3c91f8f4a88eb11d44784ef59dea0484956c2010431253e4ec894ea4b32c7c58e889d164122be1528f1505220524797873905660abc7a58f370daa0e444578f0904aa08b447689ef11f2241492c8f4324de3d3417b92b11db2045c77a820125594ac604c82d104fd4ab63ce80f8a4df0b4c37a926ea4b30ea495648af82923cbc1578f3707220acc7a586d50e721ac41528f1505224964119800325523d0c254841f115e0a02954c21f05de0f341255259855e3cdc39c829111da27bc48292590502106c5b3525991e227ac4a681491e5e0abc79b839105663d2c3588291043e026476c805d05e209441e68f430952107c652c87f08e12d9e39c828104fe107c15c8f43079a4a9a1e8c29102923cbc119822b0d9e09547a483d11e111d9e43f876689cb018c12644ab85ce0ba47848f4304aa49421bac0a5257d05269228f3702920ef478483bb1e8613941b883c1077e0e8c255821f23e64aa478a837505220a8c7a5809f0e92476414548d993de23b41184375a5523c545b38f370836236447688f113de27ac47c894d06ea3d3c92c91d3194a0bb49585259854e49621bace7306ea3d2412c86f3047a0a948e948d99dc200dc5b38e7311b14aa6770803716ce3cdc7398299244a27bc47688d98466236436c8f4906ea3d3a912c8f9120a4ab28c3c299230e09ec7a6809905f23b628ecc2ed235927963d4835c88e71a7c12143758dbe27920a4c4e506ea3d2c0a482a3053647620a4c3751e9605249618f4f0db2139420d84ab244a0abc79b92bd11064aa4239525b8026496c07952a986ea3d2c2559225054a3c5439e814925863d3c1578f3711064af436c84e50836087c001803705023b84484918513d61fc44f18815108a1042912c3751e9605249618f4f244a00dc77081e91e6e4af44418cb6a44b05249618f4f244a4af4954522586ea3d2c0a492c31e9e1b64272841b0466) (q (ReplayFast.packedGroup 6 0xaf615584788293052479782e11e3a09941e991cb1172111447689ef11f20af4784844311063d0c4a68f150602494c76c494d91063d0c22182bd1e120f4c8e588b9088a23b44f781491e5e0b8478e826510924af4934488388860ae415e8f0907a6472c45c844511da27bc48288f902923cbc1708f1d04ca0ea4928823d04763c5434f926c8887052479782e11e3a099415e8443238a0f4c8e58c408887110c76c82bd1e120f4c8e588b9088a23b44f789d305c23c7410f80a5238e0a3c8d491890e723d3424ac2c70dea1e12221c2bd1e120f4c8e588b9088a23b44f788f902923cbc1708f1d04ca087c16292bd009e3c5411f86f51e9a027c8d442bd87a6472c45c844511da27bc482821f057a3d0c1e68495254e2364221828f1db23c5495f8f4d0e0a092a24ac2bd1e860f4c8e588b9088a23b44f7890505f60c2418392c51e29110e02e8248857b22e424a92b708863c541e982bd0746472c45c844511da27bc482888291730b8478e829f23fa3cda24ac2e11e3a0f4c15e83a3252e052479784af2396099422288ef13e2246c1a1894d1e2a22e476c830b092922e61e991cb088a23b44f7890505c23c7494b88b8929b0f4c170821f05fe2e4c8c442bd82923cbc1708f1d095e0f4c8e58265043e0af415c894d1e2a0bfc5c98f4b23121b541508343089608b25c9c749013e4a524a6c2bd0572052479782e11e3a12bc1e991cb04ca0a4c22288ed11de27bc4f8890512360d0c24a830b1db222e691b92b6892b3c743dd8f4c857b0b8478e84431e2a0af40a48f2f095e0a4c1e991cb088a23b44f789510922107c95b444382923cbc1708f1d095e110c04f83d32396052479782e11e3a099410f828723520a3c148874923124a7c222444ba45223ba221c3d305c23c7410f82cb0592489a1e9c1491e5e0b8478e841b07a63d0c257844b1e2a10dc79b8391053e4a64221444b82923cbc1708f1d07a63d0c257841b04ca087c14982bd089622e479b844311da23bc4f789f1120a2544627891b04f63c241a0809701321c1407f8ed9061601748cd80f3074607cc24a48b987a63d0c1708f1d057a0a4c0a48f2f095e106c1328e73087610e445c844511da23bc4f789f1120a246c90a83431e961ea42b891d091730b8478e829302923cbc1328e73072a0e5c7708f4f252211c411788ed13de241490a827d1e961ce42b882b50abf1b8c3bd44719ce6157a225c3d31e860b8478e82bd0526052479784af083609947a6873f04fa241c4f8891b24d511160a48f2f05c23c74132893e8887052479782e11e3a09941c8923487a7106c0a48f2f05c23c741328441085e11142218f151e6e0a4c1c8923511da27bc48283d31e9a0b0439f827c87a7052479782e11e3a099479b83911e2a0a4c91a88ed13de0f4c15c8309189e3c221e9c1491e5e3cdc1c882e11e3a3c5414984b504ca48d447889eb129a11c447789f1138223b44f789051ce60f4c39c869b0d3e1cf47a5844b0ae24a2a225c1491e5e0b8478e82650f521f447a4884d0e290f4e1708f1d1e2a0a4c10f828104fa02648e29211117102a6054867c87a30ba43a4828885c3087c1e992b9043e0f4417083d316ce3c5422592b696cf027c8f2444b97260f4c8e5923511da27bc48282e108961d9e17b92650ecd112e2258f4b17260f4c8e5923511da27bc5b38c371e9a1cfc93792231e1130de08b83d10faa0d6a5b3c44b1e962e4c1e991cb246a23b44f7890505c20f4410f8ed901324af478483cd16ce4afc7a687050faa09443d3801f00c60dfc2ca86ab0ac61dda46cc21f2539112e5c983d3239648d447689ef120a0b8410f873d0ece112c00e80970136236413f476785720bd413f80991db1112e1e8844b05c230dc39e8b9307a6472c91a88ed13de2414170821f01324af413f8f0905b20f347a68705251d112e39e86d517260f4c8e5923511e227ac4e6876687a72e4c17083d102923cbc20d8441085e3c5479b8391053248d447688f113de27ac48289cd24c60f4c7a586d50e7a0a0404b80991db2112c3b3c5510ecd0f4e17084411e2a10bc79b8299083605247978391172648d447689ef120a498c221844507a239cc2b883d304f6025c04c8c3788963b625c9c2e102923cbc12a826d1e123bd47a443d39ce60b8422284430ae2110478a83d1043e0ae41e9801d0136236676c82d905a23d347848705079a09421e9c2b908960f4c76c444b822e496c06243d385b23d343ea877885c30b841e98e730396491479b82a305323d2c78a844b0ae247dc17083d307a20524797821f086e027c79b80c507220a8c01880451e963d1c3a486db05160b9c2558f0911f2095446c49e985720b9c8c38f148953195431d43d387a20f4c0a48f2f043e12a46598caf07d230da1e9cf4307a2052479783d3096232ca1e9c2e11e860f440a48f2f07223cdc21d84b11876095478483d3111d157e36d86d51e8e3d2c023855f237524fe91a822b25223cda254c395072e3b844f48f4e88131c143a791f104a10b861708f4307a20524797821f081209541368c391e123d2478a88af1db20b5404c893f1e6e12a495a841f172609ec1f6890713e2254c248493f82923cbc1368f4907a239cc9108f4b0fbe1b7449f4be3843e1ffc1e992a5049d24fe3ba87790d721d1c3a2868f1e3619f2204cbe31e850b868e58f43043e) (ReplayFast.packedGroup 6 0x1e12238c6990d361e121e9c00f1e3a0ae41a0834704a609a43d487bb1e123d247a6870506db215c170c6df0e5d0af637085130e6509ee36e8776848700c47a181491e4e108c78a841d1e6e106c15484788447087404f82a90519003e0188f4305720524793827b1e9e0e3436c87f3001e106c2118f15043a0bac17382ed1db23c247a6804f07561bd412188f911f627bc4f888ed12460da400292b30465003e0a48f2704f63d3c3f986d9071a00c47a182b91ce60af478a82231e12086c17982f107a63d3476c8099050624244f588f1124a26ec1b3836b07460e94002800f1e5e08cc352829b0dd61bb47a5824f1e9224f4031806110a6216c31d4223857a3c540a48f2704f63d3c3f9838d00623d0c15c83ab06ce249c4ec88ff12160b8476c82f91e9a1cfc37a822285c30264027847305050af60a48f2704f63d3c3f9838d00623d0c15c82eb05ce0bb476c8f091e9a0eac02786f506ce47e4121427b84f60db436386d50d9e3d2c7a487df057a0a9c92f42bd84f60db40188f43057205247938f1508460af476c82f11e120b841d5890913d60892170c0311e860524793842304f60db43678f490daa3d2c15c918705c23cda112c69d0d3223f4492823d044a0d9a15ec0311e8605247938f1508460af413d836d0d9e3d2436a8f4b0572031c04c8315050624f4484890710ae27ac4f88f2f11fa254c25542bd84f60db434c80311e860ae40a48f2705da0bcc17c8f151e123b6421183ab009e02641219209050509ee0188f430572052479387390d3e0f4c78483ab057a3d3417682f90ece3c5476c8f4b0846013c04c86e30faa090c47d89f1120e09ec219c2910ee90af60a48f2700623d0c39f873b1e2a3d2c219841b083a0af479b443385720f4c784869f02923c9c0188f4307561cfc78a82eb1db2013c12188fb13e2248c39d8f4b054e1a8c1b3838523ea475a1e9c2e705e6499478a436d80623d0c0a48f2707a60db41d183ab074a3c2479782f31e9a1bb42388f4886db1bac0188f4305720524793836d1e9a0bb417982f91e2a3c2476c84230de6013c04c8f4905061b7c3ec890913d623f411d8255250a1cba1b6c6a100623d0c15c81491e4e1bd43768f091e920b9c1788f151db2108c04c8283121227ac492836d06ce04fc1c08ee11e5e215c90b43d387a63d2c3b384331e991d9e0188f430572052479382ed05e60be478a8f091db212c41d5804f12124864121443387a63d2c0188f4305720524793876713e2241c2588f1505d60b9c76c8f09009e0eac12188fd13d6275c21944b188460a6c90a44ab80623d0c15c81491e4e0e9425584b11e2a108c248476787a63d2c15c89d508671eb43c243d380623d0c15c81491e4e48fc37184331e920f4c79b82b10ece3c54211877d1e120bcc1788f4d1db20264141890713e227543d987848efb00c47a181491e4e10cc7a4923f07a63cdc15c83ab04b208f447c89ef11da2124118476780623d0c15c81491e4e0bac17382ed0e923b647848f4d0eea013c1d582590f5214ec303c8fd13d6275c3c243d380623d0c0a48f27070a0f4c14c8f1505d60b9c76c8f09009e0eac12c853b24f608c2219d23f0fbe0b8479b83d3052247dc1af43d382923c9c1c280311e86107415c823311da27bc47c890504fa27a478a8f0905d60eac9578ed885c30ac43ef86e30eea1d143bc8e7303ba15c2111c24300120a0a018c2b900620f4c78a82e105220a4c14d82231e3a3d2c17782f505ee3c2476c8f4d04aa096402780990e7e1bd47978f490fbe10cc141890913d623f44dd8243074611c40a48f271e9e181c3f986a488670f4c78a82e105363d2c1498f1d05323cdc20d84328c0f1b7425f8f470ade1df21e9c03105d20bec78e82531e110b8601882e113d624243b38f1d04a63c24184830725890b8601882b902923c9c47888fd13760b8430382ef05ea0bdc7848ed91e9a095412c804f0e7e1bd47978f4904860e8c1e984711e9d0f4e1c687f307a608ca303c2e1124a23c40188f1d04ca094c1348f2f1e123d240a48f270c0e3d3c1c687f30466001401b836b1dc210848fa4607878611c2170c92500620524793869d0daa1b6436782251e963d3c7a482e11dc204fc1b4836b0746106c2108f3708663c741328f2f08e3215c2084433856211e2170c6d91e9e1b547a586db1e8e011c2b791ba8063052479382e11e120bbc17d8309060e3c7478a8f4d1db20a4c39f92bf1212243c4f5895911e2274449f838b071a0e047708f4f1e5e00c436386db0d9e3d1c7a4860710ae20a2018c1491e4e24fc1c68f4f07163b841178031007648fc7a38f4b231246ec2a8876485c3052479382e11e2a253479b84331e960a6c441444591e223f41178001047510ce4a68f3705c23c5415c88b9083610cc1498f1d05ea0bdc76c8f4d01321cfc37a9267050510ce4a68f37117210d4219841b05c23c5415c81491e4e1114627838b071a27bc7708f4f11da11c491f822e929b0b8478a81491e4e0e1414c844491730524793844311071114424c38b251911161708f15127e4af44768ed913de0c344248f4c88870a4423c43d3800e1a92170c1491e4e087417483031e3a3d3437a925511f227bc4e488ed05c20a7c1508f371e9610c45c942e19e9a0524793893f070a3cdc21882bd1e96462436a873b0eca08bc2a8803b24ed)))) (q (q (ReplayFast.packedGroup 6 0x4a4e41c840d10c94a463cb888d112218d442084a701c64792947c323046e3fa2112c4a304494a363cb80e1111a4a2e31a91e48bff17b42ff5285901e241293fc6710c7549f64738237019a24564ee891505c949e64c088caa4ef20e42068860a4e7219437e863aa4e320d4430526f82de064a936c06d032947e62ce85af0b76333c8fc8ccca4d713b461f49b38c6e06d24cbc9b3132d23464b288d0919b472c4664f0d80be03da5cbcf5104b23c324c0c9fb13012c9e19d8339164d27463be80931e2e01b40388b96832f08744e8418f832e18640c7526990ba46ec45c5267a396257a932c6190c2e0ee21e9c5f107a5498e3cc8890a4bf18b431c8860a4b718ec42e872b09f1495641a888ea4a716847fa5251846e0ee2922c5d3235d48fe4ee8914a46f061491ac1d1041d48a62a3867ca44f05bc482522582fa194c0db52238b1603e2910c085010200ba8f6c5f123d924de2148937128b27d44a252178bda132c2fe493593f624d24ddc68d137548463cf9208933727ec4cd8624a41320ec41f86c4a3d717c48f5496392ca258a4c3c9dd130d47f60378194a3f31e5c27685470b25465641683e7232947de24e9198a3eb17d433e51f38dfe1cc28f8c09d005d47962eb8598a3af19142e0869691d7259447551d3a0760e5c829493993da24e28e8c9ad239727b446f51c7906e20cc36249e393d6278a61fc7970b2530f634881c10d2e26a44fd816f091a30f2470cc3f11c14716324869103823d2c0fb51bf90de21b436251bb8bea21b440151b585b243fa8d2c871093a2252306c5f10c194626273863a8c1b1a2c30651878be21832812d0251ffe0b4c7f4511d82ea24fa7a7c6dd0ee93d360c28f088c1317c430449b1936626c21bbc14506ed3d2e8d281929e2b05bc49f4f098426463277ac4a51db31e644494e7383060256278863a8127024c009809491731c9445c4cc78f3e1e8c36249278cfe17b40b786490d2a249a65cc6df104d32be1b1911c994f1e343c886c4989f19640db4c4187ca0eda61fc9fb135130f647081f691071964441473783061cda61dc1cf01b2081a4f9c3f513e5241632185ed120930e64d88c37936625824f9c5ed0c8605bc0a8819311b623744fd89f511c2264c0fb865f0c0127a632a872b10c927463a4828a937705940f84973881e21924abc72b0fd9090e24c824292a70704435869502ea0d8c2458429128a27d447181f692a3058c0ae802e929b27d44f9477d8efa30f249fc695090207040fb49278c02264c4fa88e311ba26ac0fa819102061a5a492c3630741248e2878921932627d44b9490786c610a2482c601032623f64c989f511b923e60bc81b691e31be444648b9906a1c7c362886f0f1a2232441c17d036d21262f8881d23721b123becc3b114230fa351c9b311d11a7647089fb12b513963288860895f192434b444f807608ba222c64f0d1a182a1e9c68b09a6182a13ec7090e0e18ea121c871044b210444740318d96211c38a400f84361c2493e400d843600341e5863b0e121392006c21b0496104441b9278800b05247938e73001e3c74121800505220a4c150829f1e2a3d2c79b821d0e922e4c227843f0ae207a47708037071604fc0068031046223b44f7892106d61fcc2af8f4e806339cc0078f1d000a0a847a582931e2a0a7c79b8291043a1d242278b93087e15c4363877a801b003c78e800505423d2c1348f49052239cc1498f15053e3cdc10e8749089e2e4c21f85710dba1dea002c243001e3c740a48f270efa00147a48269127e23b44f78921001a0dac09f91f31dc100363be800f1e3a00147a48269127e23b44f789d3120a1114784824305721a8c350827d1e2a0bfc7a687b70f0900163be8243001e3c740188f430572052479380051e5e0e9413284af127e23b44f78951092100160068f4f0efa111478486ff04360014121800f1e3a00c47a181491ce6089442984b31a9a32cc5378c51067a35846ae887b0e4a3d2c43a876b10061b12112c1491e4e00347a787f30db21df42228f090486104437f81491e4e39cc1d183c907960d9c15e89271e8e276401d8224801b1df42228f090dfe090c0078f1d057205247938e7310ae1b7c397841107460f241e582bd1e8e1b6c01d823307a623b4006813f13de3b84482869d25261fac17f8f148efb0524793838510923cda3b3c4b324e11a76371923f0486003c78e80311e860ae437f88570e661a7441484fb1e8e17e425984bf0db6133c248897112b2255a002c00f1e3a00c47a184b3000911160078f1d04a6052479380311e860eac12182b9127e23b44f788f9124208ec005836487a71bfc0a48f271ce60e8c1e483cb06ca0af44938f4713b21b6c112c8f304650016121800f1e3a00c47a182b902923c9c0028ed9044a3c2418582fd1e9a3c5439f827d120e27c448d87bb068d08961d58253068224744f58225088900160078f1d00623d0c15c81491e4e001478483ab04a6013c1a0920d047500161e980051e5d1a76373927e89571b7439743d3801e3c7415c81491e4e0e041328341089624fa002c1491e4e00141c5928d24e50016121800f1e3a0ae40a48f2709563d3417f8f1501324a4c484890713d627c4478892512360f4c7a786d90fe608cc002836a89571eec1a3891d123227ac4f788f1124a274c2388233000a0dac35184738d42) (q (ReplayFast.packedGroup 6 0x5349548600a62b18d42cd531389460822988c5f10cfa182c022856112ed248e2658685124617fa987c04509c14c360768522a5e7174c979530b8d0e05444098600a613061442084a307ad4c1e42084a311294c16029808ca607033c4f75301893a4bfe438888ea5af072c43892d6a5fb223c446847b0efe07ec2be92fb930e239a04ac05b012923f60a88904831f23f40c74977813a0312312c62512ee143297cc50f124324842fe52f7a412223297ac03d018a0074046458fa372163c2a752f389da1652978c797199d4bbe18b87eca5db05cc1f28194a5c7139c27692e2a5cf13a42bd52e3a542333a0c3c04109bd06060c3818092fb132c2ff855712fa265296bc88d0b0619f206dc6850996036c2ff52af82fe00ba414c6e709c1208e41486ab10454aae117844b06954a8629f857aa53f19942bd529182fe052a946d1b90f4d49ae37084e0a487226466b51ef8a7e15e28ebc63510c9473e3ab87e6a3371b8426e49f593ea334a8c9c4ed0a613c4e1f692d6987b00fc020860a96cf061c593c0590c7527ee26c860893eb4abc66c49f38dc61b9442e86350a6106060c0802e93e3155c2bc898112f5212640d884893df1a4c97149eda51a4a42459c383116527ae00991ee837b08740de49df8cae4a7a4eec6491879276e34a89f293b30f848c949d38ba649aa4e5c32d164d1a4634891d6889f1b6c22749c78d92490a4dcc2a516cd0f4610e83d0936f08749554409843a10224d3c745239d26961318f1283f31a540fc49658436466a266c4bf0999133e25f84ce89a312fc268457b8d2615ea300c5ed0c0117f62f685fc83fb1a540fe41f58d2a07d20fdc69503f5160634985808aff1a4c2bf45798d2615e22bec6930af924ce4b28932917f27ac45f499d93e226724b4c9f112d123564f888d491df27c4477497f93e2272a4bec9dd12fd233e4ee88ce91a727b446947f593ea1fd24bcc9f512f105064fa814092b327d44be492f93ea24ba334c9fb0cd1250e4fd89428a8b25642a249a392b2276a4d0c959138d25c64ac8970931f269c4c748c9934e2322460c9a7118125564ec8954928327644a048d793b2235a352c9ef0d4922b64f788ac933f27bc4e948c593de23123fac9df0fe91a964db86a4933b26e43524669934619a24bcc9a50cd118964d0862491a7267c31248b7933a18922a2c9790a8905064698140802322dc008529982ea07de34a81f6a527192434bc6910d2d48de3fd91f9828e0efc1bd51e7838a08440bc8208a3bf19649494be38cae4a62441c40d11050dde10f8376888b17c422247078e0e2f8a2b6c0390ad90dd610e8374a3b7086c8ef51c1843e479a8ddc21d238146ae10f91aaa35308748d444dd89861372271c4c309c5200e2fa8802829717dc0a5424f8436093a128c21b04a10a1e10e8286849b086c126424b8436092a124c21b049118462f886108c1717c4305460f8be2183a2a7c4c70a9d137e26184de89c3130c27044f9898a13e2147c21d051d0a2610e8288851b0874146428b843a0a2a793c1491e4d0df610f837c86ff087c1bf437b843e0dea1bcc21f06f1461610f9184a34705f48d14cd5892e48da5cac83b23752e4e10e8b92915f086c45749d1843a476a4c9c217016a02b44bac02f12a205dc0da48df9e3a00141aa44af93264a845ca877d23f24bb466989d1172a1df4591806d25d2332c2e0883525d2332c324869119aa4b542578621135a27b44ba88df0a1a063c38688650ca24b9c6684cd58d0633624e8cb950efa2c8c0368cd506be0cf42e28cb3106a0fe44e890ed1e2e19542968864a3f3334c3be91f925db0fe465951f9a3f233549748ccb00e64bb466892bd19b14bb69748ccb0cfe4bbc97852e98caa1cac96dc83510c947e644e8cd893274a846698cd9113a335496d8cd90d060f7c5ca86490d221df49748b2300da264c66591d70b8226b496a89ed0c4205bc0b9897511be2f9465d850b031e0894264814d196619bc339860b02a233424c9cb95106a19243488a4714921cac976885d19a220142f691f9095e26ac4fa899325ce1802974d2db19b21a0c1ef8b950efa4bbc9748ccb00e64bc696a85b301763332974cb9525de291c52492ed25d23342977c16f02e62f947a68cbaa5db20d4395885d0be2207440d840f194e224c44683c5237e4bae277863aa5d320d4395885d100a0f7c48292e782a232ca972c17f0a454b8e0fa86650af54b8627685d50a714b7e29f8556a5bb26ac4fa89930bda17f4402885ca5b733645ca877d0ca2195442c8cd1199601cc659840f102605441218cc308f2118c7f18f3f007e024496cc01f02d54b5e0b992d58c921a440ca91d1095d47160b791c4a5a71cac42e4f4d89463d32968c03d01154b3e09a8092a59b05cc1dc48f1907e23c2942c15125094a869508cd6a5971a340f8816902c24b1a964c6fb0e654b1e056802ea58b13b431d52bd8ca2291c524889d19aa20d44308865103622e295cc94511c54ade41a8ef4a56b0d8c846524b8a3618ea4b5d24b12d54ace2658ccc93ef265c4fb52af913a3352954c8131965036e490850881b3036406d802ea54b05e48fb52a199b22264669529f8bba02240da86370a714a7634a816f03ed30de4f6897491d323a461b84bca537256c25e529982f2085404481b4a52f167c6705263894a498a94ac00f0c75) (ReplayFast.packedGroup 6 0x20043ff888ea7432084373860aa73f23540ac43d38c9e0f4a9cec7470a9d4e6e3278538a733052c01753978086011430540d9a70a0362965d1b72595036606c91bda70a0834105818323794e569048892a727026c07b5391a37e48464479211112125f62e0897ca71f174c3cb87eca71b1c5c9c5c9a111ed4e2633b8572a70f074410552c78c5a18dc29b48c792d2231a8cad2c707164652963cfa5073240aa4a9c46312a54a4605a92c69997332c26641cd839a4a429c2c17f23194e0e38b8079270323044e2537f8b1617929bec53f0af924c6498893b264124160a88904a6f719dc44852af83064aba9bcc7990fcd189634984e90c4924c60ba8930937b05444de41c7838e153c33e5377838e497249dc6a312754d2e9a581fca6eb071c0f85195870a3ea2498c48b232924163438904924b24c44925373901a202c6bb537185260a8414f90d6a6df0a6414d90fca6db050c0c452d980264b62913c67f244d3d2e0b78f4b25394dae0239232a6d3174c3f6497d80de4b5206dc6850a7e036c3df897c8dfb14a428b863a8df71bf437d863aa6c319fc300535da6c20e6c9ae5367a02a4d9680082bb1fd54d8e0b98192a6c3414c1c290388bff132c2ff535f8ff646124dec68713794d761c6902aa6b70ab40cb5359850a114a4cbc04302d524c64cb8930924b118c4925357a40e246a9aac4ed0ba614e226bc1cb08a1111626b816908894d4e4709330a6a316849a7c53f01aa4bf29a4c6550e5614c24dec17310264d22034c0f10b3500464de806900214d363a782ff05154d2e97d857ea6930f9448253478dce20929a2c15126870f940c95341813e0a2a99fc79b267b173c2cb533b80ae4b4299cc4c70cf94cde3cc91aca66b01c4087533389d203442bf53318cfe1a5a997c6f9237d4c7e31c820ea6371be436f86c4a60721b441352f1891e03340fd52efa37e2232971c48d03f1249e0a88926a57b1b8c959c7430d8911464388450a553033c98d857c99b31a3c33e4cd780da3c4a669c233199725c447b4cc38f421e743624cbb8dca1382524c88d111e1dfc23d8a490afd073e0e780e7040d32ce27c863a964721ac3344a49931623ac0fc4a47a5c607d24fac0fb03f112be359882081d72c8c4fa84af01d6194c6698a471492336444c8cd7106a0594346860b230e1b9c40d8ca7111a19ec438847913752c8e4fa84af01d6194c2f88cd3148e292466c889919ae4af420688350356067c0d28cb3197618ec3be868d042e182c8c38b230dce206c653888d10e246fc661847906f213bc2318363199601c47924cd18ff22082667c17b011d32a6438889497cb13b42c948df860a470a075c0eb19b10dbe29f866881d7237c0a689f506de332c6698cd10cfe18fc44c8cd7106a4aa430089911332260449980eb195222343cb8be50b4e333a654c4af1492291c659865910e221b466188b908c6477c96d8cbb07be24925f2c4af148e29243bf87970f32333c65484e90afe03540688be526522c8a8c4c04509bd3a4e31c81b6999b1b9c27148df93ea0dbc6658cd319a219fc31f8cd91132335c41a92a901d6237c66685b3099617f44c889811d262234337867b10e211e40f84e938efe1e5c6678e7589d247ba46fc77d106a12bc32c8a4714924c7c05d80c1011e05ec02b80590c7617d445c8e8504b23a4a075c4af0cfe18fc108821717ca2c8c2e08691135226ac4d680fb13021c7461b85fd25662c8c41a84af0cb2291c524877d00e203ac46f92db0e1a1c7c392850d237e13a4978888c91bf2c8c3be8071095e06ac2068857197605d49818ccf0b9e1e5c97788de81d71964430885d0356067c3868e7523121432072c0e501d600ba4b2c05d12c94c0e2749302a657238434b532982f230ec39b8950a4b720d4446437186e2200a921c4cb22f141962dd869686df12bc66989f524b633641b781a726510dbe66c8cd313ea490c99584af24b602245918cd106de33342dd80870106019c39590650ba6333c29f84af110632ec33f863f0d2e26d4468932f17ca05e429180c702114cbe31f867f0d2e26a44c080fb106a05d406781fb0afa11ec996c77f112541962578883164633342dd877d0cae4cb429892330d4e093c832532d895e220c59185bb0efa003c832d06504b23fd2995c4af24b64cac66c436f99b2291c52484af010e020c8db86570d1e4cb40f880b3005e05dc0a581b708f20dbc21d842f24aa1042996c4af265706ac994d2e924854c964c389aea62f4c5c30053238bfe4c5e38e89ab0d2d4b8e310857aa5bb16848f7525b99a219fc31f8cd925c64c8c66692dd262e1c744d5889919ae496c2ce8696a4b712bc32b8a490e5614e429a89eb0c6e18d431784ed09de49d492d52dd895e195c33f863f036a05e45f293250b3a177444c8b2319ae4b7434b5325895e195c0da863726494c8e6688cd925c612bc5238a492486176432b931f0e5605740b189eb016600ba971c4af0cfe18fc108821717ca2c8c9918ccd0b761a5c92192dd93561c744d48981095e195c39592dd0ba6333c65980cf10264b8c2fe9327899214da991c4af042e2c8c32b85d9264616bc66784ed264b14e43959242a647176433f863f0d2e490c96ec4af0cae1cac29c85350c6a132496e53218916070494c531f836a0304059931d82f625d298dc66503e94c6627685e4a62f))) (q (ReplayFast.packedGroup 6 0x16cc2dd8b36a96b1dac3625091a1221f9a105c5a11c01050e0e2918d0416026c0a154b3807a14ca98cc537263214d2a58c057011d52be2cb859b09da17a2a56c08313252d8e2d98b62a867194ca1954ab89e25212a54cc3d0369529e2a6809501e552963c0937ca947004c00a80f2a943272c199877ca93f26744ea549d8a7e033c0fa92fb0af5526e19d83350ef952661be83dca50b1a14942549782c205a4017549588b6117c22e8cb6932f265c0f850c38bde430a864c49b10e243229acd359101a202c6ac53599ac2203c70650c9839611dc9ac441f883e436c896842122a1107e20f90d7083a432220fc423083e44920e3c4c50be618ea05bc0250bee071a057c0af016e00ba3bbc4ab0dba1ddaa49c2f305de2252a48cf1f0ca620a4a19531d8c5a4c728c7c62b0c7221048c7548f8d521ac4399548d82ee052a749c62b1d25522e10f821b07b1522631885f5290f0df41ec49b38c5226caa42c5390a661b84919548380a600f404754818cae463aa3fc5bd0b72168c5b649218bda1a144bc407f9242142203ec07d000201fa591c1c1164551f65188a33005d020e0bd8083036950ce0b291eaa7c3210441d837a8bff038c3d2859883071a142ff41438306050c01747b784d21eda9ecc21727b124164098904a653084c99449238c82248a4f9c6dd13e5091e10d8246a6df04dca1953178cfe4c5a978c62927c117be149936e8a8b05d497841418bde0502260c4c10a894f2637c93c887ab01841ea536d80aa4db29e9c74f27a54c4e0c29312a617190c98549b9843a26e21e8c2a707a1102617f8408a64718fc33f93228e6f084c39b547b838a08440f85479907e20ec8df8ca711214a1e2f89286a7a3169c2748578960317c4346858f8cfa029c2c748f9842223e24f8c53f13e12afe58088a111322afa580cac3114e2c02878c5f3098a196441a863aa19b2acc4508aea94ab11fc23e8a54a16319449d74f1f8d1a4f425cbcf1f04de2e5a7a8d3bd07023f5a78fcf5104ae42c2785c5dd28e93bfe77f8f1f04a6099c7854f01870a3c02223c4470cf942e687890cd054242e2878c293053643c2a3bd3d7056d5196420946495ab43dc7c882bf21a12b2656a85a10b662b2256acad50b4e2b1a9e8c65327a151d626184c50112195c29954738bae51c626384c5187d3c7e77f8f1f04ae42129a4c4c3098a4d22a30d46128df22a444e8ac30d8951b6328946b8d1a182aa34c6510c15519e32c85f3098a20e4a32c17d0c754d4e9a981f6a8c351843625463830a0f6aa30cab7113e2be2a2fc38d1f49517655584cb1565516e150829b21d2432c4dbc09f136d4fa69f487730e8a22328c9d10504a642b2333c5d32325109e24d92fe884b109c3338424a8b31be43a586c4a7e302943a793f0a8af004c00e80c4a483011437292408f1f1e543c786c494cf299c53486c4a8ab033c694545381a2309a9adc09f26b5514610f821d08a9513e40186c4a89b1d5436253ef809e4fba99dc1292675512e02b808aa8934e2c38a5447843a0a3435d802ea88b027c143544382420bd407c5441878650fe37f824aa87b070494e543b91ea230403a543980f250de46088f4a86b1cc43bbc6b10eed50ce3f1835ea8631f7c1af542f8aee2dbaa16c705049d50ae296808e848f1ad4123802ea8531bfc127542780ae014c1885425a57e24248f091dca8471bfca10c057049d507e382824aa83b0174124541b9a26033c59554198e761d92a0bc0570499505602b8248a8271bfc1264bdb81a203345ed5411a4f65002a07c6d90fe62052a06cc7f113a31e2a05c04d19055026382824ca80f12cc1a04241809a0902712c5bb0b4a16dc71247b78d9e1edc376938d045950163db94038dda1c5aa00c04f05be320a45bc73b0f5a21fc3b147f58fea22da641c6f5047d32066428c830b4232029ffc9a9266318fc99853fd847e4fee38b93f99342240a311c70523b50ed632c886487670ed431183b2a6db06649b653f7814a0bf414553f5806608ba1bac749054e0dd29f9d1e30ec94d5e39f82c1068a4d5c13f53f1860a0a2a9f7c2c5068a483411f46998d321a7c3b253ed80f225c44614fc7870a0e647e343d58c722234447870506120f5412853eb872a0e2c88b43cf828e0f3c1bd53e98e861dca9f3c79309e6164a9f2c68b0a8e173c3b684d90ae54f8e29386e10082138a9f0c6370a3606d29efd2330a654f7636e86e310b91fa62eb83530fd14f6e30a86210d2e23840fb53d982ca1a34329860b230e1b9c05a80bb015a1384044931d03694f5e04f828ea7ab0104370852709c14f4e176828aa7a305943054f319e6209541358f0a9e633cc412b90989dff09a413782591dfd430686090d5052643ea860c29f053243029e7c74f268142463cb85e10fdd3ca677b82571fed3c06794826f04b23c02794d09104ae3ca29e6c03f01214f2e7f5825920654f263e884aaa78f4f1c14f82a122a14f1e88182a321e94c5e31f9316a78b23444da53538c7e4d4a9e1c2ed27831d3c14453bf85363eca9ded3bd072e0e547e753bda2360e7c7e3402b805600b490449658e0a25929ddc89915054ee62be93b78cb61a5a9dac891112620fc8df53b381da039c01753b18d521e9a9d7c68d0c114eb63cb85d70fd94eae23d877f23594ea634186811add4e9e3d291aca74b1b8c41053a386f2) (q (ReplayFast.packedGroup 6 0x569e1f68194ab4b008c01484c501e61652ad1c98101f6033c94fc1fb03f2188494f55a182de07ea2ffc2750efe0b8a2eac5d50bfd565e3939596ab3f121c0fd559d90e254626c4c48d1b11566e402943326b15666191810eab2f1c8436255959ae216b46bc53398be64ce2ac9cb4d0b5e3792ac8cb5b0b8a385aac7c7030f4d563635384f8ab1717042d38b5088c311846e645d18396078c06193cf08a5038e07185d12b13151c2cb558791ae25b2ac2c67f0bf954f62a3953d0b354cf62a3933ca50b17c42a385cf27ce4a1299fc547267d4e3e06a8b7281d303a49c7558192d22702954d2a90c4215fa388c1c10e2154862a385cd17c95316037810ea76f239c07d898713524edc2bd53e5a98a26a29d5c88d111e1dfc23d935103f2197c3328697264a15f2523c5af0d021a5c4d480fb1302291a284c8a7114622642848e16a0cb1a048325285a7ca54828fac6c510ea47d232dc65f0d2d14262848243250a229c44c8647108a07cc5ad8219157e36740ba865b1bf61a042dd8697135203ec9d585451c0a34743cb95628cb721c40e5868f0cb63814abcc5472a7a30fa32dc68f048636740ba8ac110e2072c2d780cf275626a4abc86971c1a196c2f88f1f25fa19f426c9580a757033c07d898103f64eac9544a478a7e033c523557b930226a4949535191ce03ec4c389a927714b8e26a8572987f151c2e78c3e8a134a1445388990c8e07cc5ad82191b9a07042848dfb0b761a0434b89a901f64c846ce95171a3a1c4606692e28a13070444c88a70c8e4d446ce817d2a2e210468e80cd091a07e447280fb186e26a4abc8e0d0be2194c78f816507a618ec2648def09ce1704284871118fd55e633f93310d2216bc6f78e052aef151c4e953519132229c4988d60a50b229c44c957b2af2226410b9557114e36744518e17108a2f0c942957726a218ac41d81df297955de3408dcd264203ec4d4957725254a16abc88a71132367410b8bc307e2555c70692851ac1560e2eb8c3ea6a321c444684270f2e34749a88e04ab031524904557f86a24de2abec4f323c955e645388992af255ee05d8dfaa44f054491355798d02085c45388a31132090c5e18e171b9a545c68e89dd2aef16cc2d08def1c0a27b433b89d29e933d2412b90aea3e318cc0bd91f0aaeb13cc31d420b8b72082aa3ccb95194d4f365b393cc9a2351e44474d0f9a2216cc6874405839651421fec3fd17160fec5d143fd87fa1014628557385364012ab8c0330daa08c26a2c80f13b534062428d00997b35142338cbcaadf268c481556d8c1620a48c3440387ee10042018b8691c32384a1e556b82ea12140fd5569853e1edaab3c25d281517fe27685feaacb0f0c4475563893646b2ab0c05d049d168e2d18dfea4a305d42479250aabf1b943718608aabb223c4468799094d556e2d080d526f9469e0b791a703e94ae695c842aaab3014c017555782de05d45d95555806608c2aa9d553064e0ca45c0555396660cfc69f555186360ccc599554f86420cb4656554d8ace4622aa5cd2f019e2cca70dce1b03f1552632b8083005d5286193810ea9372104250888e9a03121c68049cb93965284a4d8b1eaa8f02742a7554580ba03caaa1c635111939d62cf8e74aa83134c78f553f88b6377aa9ec62f0cf954ee2698534aa73030c23c55198f3254624fac9f512b554de33e91b90a9d54d60b78904aa67161c31d55318bba1fba993c4e7264d4a862d092a0a1930d74864835eaa3f14fca8f552faa5e1e5c3cc8d28aa5f393c3d28d36aa5b3c7c0229490a6e754949b98d82a5f7033c29f92faaa570ce464c5529987a06e226ec6e509b94f6678f84c327b1549e11b8d3aaa4b4dcc4078e5ea5f707ec97d951eaa471d4c2a7552190ea19f2a4ec0cf0a7e1a2434a81c1090221ac0fc949d11c618744bc551f8b4a15eaa8ec6311119546e87482a521954cde24d9336a547131495155199082128444a55179082128476c551581620602a89c5bd0eba156a70dce1b0219527634a949caa232104446549d8a7e033c2d2949d03ea186c4bc88e2a39347240de472d8dba1cb2a87c53f124154364608078aa17542c19483351955542e69b831b19d95426a848d370676311aa84c32106523262a83cc4706361df2a82c487090a3412a81c5d5235d54064b784cea94b168c06a94a4a3df168c06a81fd25f652920e4d1a929be072433e46698a7e2604334861b23dd531e3cb94c6a9ff121c2408d0aa9fb123468b54fb80e60652257c6a7095d53e61cc91409f8f3f1c889838b1fa153de13e824e9c4f1a9c71354f5898e15344a8536b8d4e4daaa79c013018953c604d94ef80a603caa76c7d3111953ae466810ea9d3026c0794145828a0df2a73c2431bbd5396124824b00c209f2a71c521187a1382a70c1d90cf9537e055828e89e313c494354dd8e920a32935c51f24d5536e35486b910415366029808aa9af410c7d9818d1df1535615294c8a7d71b9c7eac04524653f369f58fd507023f32a69c84111255346159877893a3274404f867d299f21bc14654cd8dc61b943084b238d2a2c8aa65c5bb262d532604f80c4a98f175c2cb54c581f6151297bc79725ed530e27a859aa9831a3433e54bf89da4a1aa5ec68d27434e848f5538f81de00ba97bc9d3271e19dc2a5872725ed52ee336867903e152e6246943ca96f) (ReplayFast.packedGroup 6 0x196a71cc871111938ae0a884ce9b8714142664ae9888246a2568c05b00be18ec0d492d90ca2104a3a9cfd107363f5a3a0c753051517360e0848103f1136e68e889d1a3113566cc889d1b3903be07795ac89832a141ebc17d10720f5a0fac8410f4a128444940c989b207cc2e692e3019216742d785c10b8a07d445088350cb22b84aec8ae31c5227a439581ab081a14e429a955d09de1352216c3e1097907d626c8dc31bca380439591df1b26355c4a98e0481934b8c2e684d903e607d426d80c9085a4cc445088350cb21a3c57095d91c9a2b8c78f94332a8227ec40d8d75192638a445c8ca708b601c443291df11264ffc0d584a71b5a0de41a7836308f23c92216c4db019207d44d480fb26421c444508d2f1b5a545caec43d7881a522a064c4db03ea4b8c2e6855115a203244d4933126a103260e0883501f6250c990871103f207dc6c98d13019205b430e840d09420f5c70283610d0621ac591842d08521d0423284c095a320d423d848d1a26381444e8ed91c01136e26c81f51baa13640fa88a11b8507d62e6883525c6196406781f509b6070424081f92b464ce4954895b13521dfc99888a1115222344368ad12a82433457495db2906176442e88270dc61f92568c835111a21b45688e2b1c662b4c78f88b927fe359c643831708b60fcc25e44db83ea033c97184d91c72568c4d493310cb6228499c84da9c7307d42e6883509b211ec24388a11152224c68687991bc1136e6e795411bb107d606785cd106a4b8ca6f81c103ea568c0fc89a926724aa4998877f111a136c5598ab11bce3834a4191df1b2a254c6ac44db8d1e3c7caa089fb098637bc5528d53113a46fc4a98deb0e3e477c6c741f5a9be070406785cd106a4b8c07f84d908f6122c71c933111261dfc95481f50c321a5c3418e0d09b63672a6fd2e309b238e49988dc52a823734abc8dbe9c73173441a8e391351520e3948723237d4d466fe95411c0a55e46f244c18982243c13f465b83f607e430c865aa66b477c43086df25094cb619c933489b7103441c847b02fa0f5c32c8f1f286655040b284db10360df40dc801f011d4aa64739351130e18542bf4e39819e03ec4c095a308f6224c3bf92a88b9b14242e685af1c71173628485cd1c73380c4508e588b9b520c0e092e30a12033c71c95a303f226a499c93310b9a2284af04e39a9064b8c28484811c321a0c71c93310d22173271cc4810916366c420847b019e26a407d89811c721884996857ea90713642848dcb1142378a71cc1c103ea24fc71c44d589aa46fa4fdc81d0ca227ea4f9c65513e54d8631f9360907b18fcac24371907a0dc20c1c64103054c4608994828107195c04152a78ea6537a46cc3cd05f6110446c92a7051d16a6346931081b716a406d52cb816a4b2a97cc64125f14c0e3719302ab2322746a055798d061a4298ad31511255466279859aa7ff1fb42b287e6a67319142e080cf2bbd4b8e07f95b0a50b1fec413526d87f249b28ebc62923ad34b606780cd1a592dce2d795dd27fd173670595411bd91366ade821709b217345b98b5b1eeb22a45c04b738b9a1424ade84d916e620d432c868f039621c499c8f75250a151c91485f10bea39dc3d288a92bb6090c6dd8afb1a7e19fc661854527ba03ec4d48691266238cc2ce92e2a50b173428484d916e620d44388e770efe4d2caec4f758b9a56f4284821709b22dcc43881cb0d1e56447ba8e05245217c47069331135203ec73b87a51a3a151493ec2431b393dd641a88711cee1dfc9a54e7790e2496a2e6c8a10b9a56f410b84d90f3b22745ab45cd91421a0c28495bd09b22dcc41a86590d1e072c4389339113a090c92d84271b32346455c877f0a8a4d2c07d8e011352151c3ce87a10d2247d46f593dd0b9a4b8a5b9d5d71142385226cc8712b7a085c0e5868f0a1255e473b84d9106a496c213888f04861dfc23d8f7516b62d145b98b21166605d4190823701aa24540fd4f75911e11ec9a595e31b5a34bc649832724fa151226cc68f039621c4abc8e591706386406785af1eea57744d493311cc6090c2f894331e3e13646de867d104205d429e883b25f93dd624284871b7a54646a04e778d1e072c4389579267256f410b850903e61a0c4508243266e03e49428659106a496c447877f283e11ecaf18b4116a22cd45958b1502ea035411b83e303f63dd473b88e7033e19f44c3863b0a7a139c2c055e3911e11ec9a58d1318ee364c2a280cd064608dc48ac91511cd4d2e447847b019e16bc9d586190c2a4bf4332934aa50b2d647018d9b1a3616bc0ba848f2b464a144d493311c154a160e5868f0bf2550494289ef1bd9578673195411c69577e27493b6abbb16bcad155db9cc222a470655d99cae22a470255d79c2a22a473555d581aa4eaaae9c3e5244d57460a89316ab9f1a3c2b3860aab9b0fd41f28d9c93df16bc06786450d2213a44d493b7130227ba654c49b1951572e3cc925aab931c8c43255c7885e0f6aae2c6e3104d4a1655e8e0b250a380aae1c5f70bea0deaae0c8a92b7f22846c255bd83e602ec10c55bb881e49c2adcc0fb2b3f0354acf55b79aba22746b04e159c32227470a55b5881e27a2ad9d3250af556c60f98218a7cb4f9499855afa3620be4a9055ad8a8e530aad5c5ad01aa1e049a881faab4f01b4ad3460d8ca21832ad4c72b0a69))))) (q (q (q (ReplayFast.packedGroup 6 0xd924dcc38b20b6404cb2092c109610dae09f87f3240658b21b2c38b027e0dac4dc87f324060d94211887b13c1480e368892b10ce33de43d881493733a5c31d490b90b61bfc125824d28820f24031863b089b19cc447436b9d1e18ea0abc6ff06c2055c4dc91951faa092c12694410792018c1b58e8f20ae18ec42d893c86d751040ab813f19ee242c1b5844c99ef1bfc125872f0fb2534a485c90b0fbe0a9c1ab444d915e510437f824b079208341b0844d17ee33dc2438d4c9fab0bbc4fec2f311250daeb2b89fd208d0d961b583650fe60e8c74b89e693fb1074211900482af22bc37f813f0d8e1b8436f86dd20c241c47b7839f0fe6055c15c82ef05ce0bcc82b900f20de1cfc04c8423050648e41b54157873e17ec01c813f049609341d180572c5a3be4494923d12de22d447684cf02ae01cca1b49b98dfe04fc4dc838b12161cbc3ec89fd2882224a4fec2ef1db1242e4578f6f1d2a1bfc42b885b20e2279c1d183c9078658b4006905724060ae417382f31216403c837873f0132108c14149e1a0263a1ca0789e713c20e8c91e962c884356546bb43d1aca210541e88fef08423fe44dcc7df28620ac405d8778934f228467648ab8dba1f7c4d388f12c9d108620a965107a23fbc1c58361084222ac7fe86df082210641d1818b02fa0f744fe96411fce10c44dc49fd871600dc09f88ed11e648f446b836902ae1fc42fc882491571054b28803708424f4c7fd873b0daa0e2c4fe88f7243e1eb443d8763053622aa4fec03708424f4c36a838b2c8222ae7f387f31ff61cec09f87ad10f622ac20d836b1256487c4338761103215442fc85fb1fe61b847ea48ab9372224a210c6d5071604fc42288571ffa1fcc43d881513c222c44f1923d11e627f4b16836b2c82477420d8fe705224f0c7fd89b90f5a3fc423e88aa87a30e2c09f8421108a215c7fe86d90fe621f440a89e1116248f4479836b2cb20f447fc565985464772210c38b006e4f4c20883a31ff63a1445b8ff92c2e1f7c27d83d1240a24a491e896f11da108436d8ff30a2605f420c442184660a443bb85510ade13347f943d1883610742108ff107a23f9a45bc6d5116d4f4e37c93d2acaf1074210900685031cf414044159fd21bfc7448fa32ca21054422885710b6409c36c839f13ce0e8c1de9015027e1fccb16892b10ce205c40a85f90bf621ec80e92412045279e007824f00c218ea20acfa3006e3fa437f8e892ca210541d183c907860ef415e9015203a0e2c09f86db13ce409c36f873309f61bf480f9657204615542668967247a0da43f88820acaf1b7c39787d11125279e36d813f071600dc2fd87f32c5a24a4495923d12de219c476856d099e206411984fb0ebe1ccc36e9022882b3e8c01b86ff1d12093c20a801f00c2062c04182bd0e66407435586c70dbe1b741bd9027204640541cf89e6aa0323d42fd9500acab0e7c8ee565382620d7a9e9d64f1ff21f6439a872f09f61b1c37086df1fe63ff41cf85fb099e25bc47a91dd2c820a447f3809f27a5594642988410821593e3ef84aa916f0a8c45b964da3c608cab25c2371eb9592655f9647956e2be444d8af49a37591c68d8d391136345a68dc8a11132346ab23cd411a76229c68e56459896311c44c8c4ca823504411856438f761f3c3e39180ac830a6c8ee5639853658e24f3c87b13cd50c61589430802b007400a808eac7f0f1c4298410ac7b40641298fee9f9f449cb1e839b070a3f3ab1ed1271f920e347f15127873e0e641c59126ac77007400a808aac731b5411988ed23f61cf495854198f625062b1bc7af28313f6e01b803b1fb558d61e59422ac67536402991e701e958c60d8852f0125055e09f8156ac5f216c2948734ac5b1fcc1b454378db20e7c01b8230921b00d4a1b80789193026495f80d711922432b15c255046158a633d820ea6c70fac9b1562781aa58960ba81faac471e5c90492eea3fb192c8fe56218d0216ec949561f8cae5212b0ec0532725586e7d38377205158660e2820e831f05440c7930a999f06dc66781b2ac2f1f7c39a49e7827e17ec3f9815713ce2062b0ac13f02a5584eb0593190bd15846014801b0189583e013801901895836373930eac1719542f456098dbe213c4105607ac0e0ce419e8d18ac0f2cbc19d8b2aac0b007c01280f6993f327c63c8c9b114a3262b01d25d06ee051c0da4c9f993e228c44c8ca0993f327c44e8ca2ac0322645475437a86e113aaffc0a5051d47be0e091eeabfb4f140865507aa0e0c841968caaabf712740e892ff235a18e49f8820e94ff43c453f55f99a8e33ecafbc23718b157d60528286a953194c0b394a8abe71fec1bc55f19b0e22846af55ef838205d424581fc8287077c0a155ed8d921bcc28387c10e2d57ae36689a52bd313344b488faabcf06ac0454e2b8db623bc4b48e2b04614c7e14990048b1f163c98f450d8c321884286511babce449c1c8911aabcf0e141c09140abcb0fd448255e3846e0b92af0c5930b2e13d407955df8cb22182aebc82728d22082adec04f058a08fa6b4c5fb073e35a2ad8c27d19650a263a88288ab5b0d3c3c787e6ab0b17c4ac254bfa58a52fcac2c5f5104d53162e094c4aaf316ec9958544aa8320b41f79250a9bf090c420828f0ea222329ffc637040d4d4636e8732a5c719840fe4fd78b5e57749548fd19352) (ReplayFast.packedGroup 6 0x1b346e1535983a221c424e8452a56348748fd91cd0d3e4ac231bc6290c6e18bc37d851b0e614d3686a90a305a23e5299ac26f1e914c961088522a61b08fc9fc8714a5f33ffc14c9018a5e322ac3f252e38d1e54f244ac4a501e2225433b867b0b3618dc10752c18b664cc294cc839081a196499a5239ab864614400867ca4570c8caf1521580ba0bf41244e159c2a22644518e16a40705ec986480f8042009c07b480b901e202a8ffc5f506f934760e293129a030cac68e49cb89923c7a19bc9cb01d6340463d833716293406197833116ad30a625291e697ff203c5ff480b90163002601c823204d2fb605380f6901f203c61a88131851203e406880f18552fae6808bed180611fc5f54bed88fa120c5f6407792e2230c03b480b90162fea8fcc17b164d34062408d00a3e3551c33e51c9849e068413e5191a6b2386470588131abd444e28c805909f1342636c95549a0734245f7848b1a05419e31d91b92b1d416e8178523094d40be0be8179094d3fd60bb91f08b0746e42c1854e9fab1e5c92d4fb5839611248e44fad8e1a21724c5c24305124f04446472f9cea1914340898a89531cc4397883909513da67b4919122be1eac8b04f69a2c645a43e0916c9dbb04b408b82068bdf4dc42f790ba9d231f644554cf784aa42823a9c753073e53e2669c397071a444a5bbc5b716eb132c97c4b53810202240d08cb293fb1f5c45549e38402510a4f0c1af033e18ea4dcc033048249ec117400da9ca0f2400641438086050a495c92b16a5262e992869692572dd44508b769253187c2c0490b91c6239c4bc89870c361602475c695130a262c46988eb25c5231e031824c916f120c25e869d2c4d22ae45c886d24b5219e17a830d0fd920661f088e92531205e3b686c48dfb30f4ab646d18dba217a289c87108f1108641a8892882b229c92d8cf487a3533430891870ade193c98743bf85fa0dae37f91da857b17cc2fa86710ce65132145cfaf0bf6417213fc6e109c5055e2aa850109990266b28841502ae09fc04c83bf06d60a2c15e86ff10ae216c1cf9039077a279a15ec28b06d61bfc1cf8419082205f41de90390dbe1084399428b8a261044289836b115e1bfc1de83c91ec60a2c15e80370daa40c4817855507a2093400e80571dd6140408184cd12de47a447a898d23ba5904143829120024d3481b43d185ce0bcc1e845139faa242a1e8d001206e0a6ca1243bf813209fc7f5851310ae3ff443d839f0da2103c1df83bb0fb2224a1dfc8571ffa216c742840f077e0f4437d87310dc23fcc30785fb1af91b4628988571ffa0e7c42d840d0da21bf440b841b02620d7c1ae8291050a0ae4b2a8fe711da47ec90a4817a4ba580c00f80170a5a04dc04746fd9ffa21ec7fa87c51b091b463ec925b1c72171e43683788a2700dc9e984110776534a258c037073222da210c65725e218ea1b2c6d5006e5404b2a409984fe02647f58ff90dba1f7c1b296172c9e13ec35886b311563fbc1cc842109623fcc3ef82b30ade1dda258c0370db6334c26787c30bf220947fe44218dba10ca1b2c7df0dba3a1442d83650e621acc8fc86fa86cb215c7fe839f10b621143ef83d109f63ff436c839f006e3a141b28ff50dfa147c0a38ff306f61fc421043659ffa0e7c3ef86dd06ca051c1bd82b323fd10862fd87c32456205a1b2cffd1d0a4b14289836487a3215c7fe885b1d0a0efc96286fd0a263fd41b2cff30c1e17ec210409981320d941b5ce8b077a570a1b2c85b0dfe1cf41b54099915e1bfc49e90351d2a3dbc01b83bd0e7a508c125942905160af477c82b905ce0bcc00f804920ce4184807906f2586140408186db013215dc83880d7118e1f0a13fce7d1f4a3e7c1de86ff13ce09fc42d893d1f65055eb28841502ae39f47cf86ff0e7a0d947d9893d10b60dae31d89e700c60f0c4fe824c86cb22bc7aa8e7d0dfe1cf436a827f07860d94126805700c63b7431d803310b60a2c15e8faf1f5a14040818555099a47a44c682871f6a1f6439786a90f4e165433b888e850f1ebc143436584fe0f0c7d586d51cfa1bfc39e82b905ce0bcc7d08fb5053612c4484890f13c6487c1b2884510ae3edc3f9838d19ed0d9673e828b057a3ebc7d685552c6d09fe4578f551cfa1bfc39e9423049650a44f38edd05720b9c179804910b63e847da828b05363ebc08185771191055eb28841507a21bfc0ab836504fe1b7c399836b2852020c20b436b86ca1bfc36f872f0fb20f0c44942878aee171a13fc15706ca22bc37f813f071609fc74b8f710e7a0af401b86d520c612fc14590690aaa0dac77d804b0a0213344b3896f247a22b447a809701324774809829105ce0a1c125841b074648121b5c6ff2846015c1e1824d05720b9c4dc428b8fc61bf439a427f8716055c1b286ff027e1fcc368827f049609341d183c900260074b168929125648f44b7921f10ce23b41b580372cb24774148828b0d521ce4a47872f09f61ea43e1887b10321d842fc855124663a4482481ef03790dae3f9838b027e59047438037057a0dac804427f86ca22bc15c82ef05ce09fc74386ff0e7a0af4804803710f617ec36887f3027e48ea39ec62d0792279a1b5c87b0da217ec91d427fac821cf414d88ed23f612c413f80991ed10d9637f884510ae216c1c5890b05720bbc17389b906d60e8c007942900c2)) (q (ReplayFast.packedGroup 6 0x18448308c3b0bf63be45d2809904ae315a5d2d4d703662e9274bc04509c247b491947778eee0a8cab94777a01e0a64827427b852208a41138a7f04f61ddc14c901d20191dde80e904c84f707bc0f483d124821ddc7d8905f0bf635ec6ac889b1af908a61138a7f05223a5c809829b053241c482981ef03ba484c114906d0fbe09ea114c1ef1d2e08a41378efb007a144c4bb422983d207bc1e8924120c64c1c98f86db1f6e00dc11888f713421c5c37690730faa0d7a113ca7f052208a4110822725ea0a6c14c923920e2414c0f781e907a23edc92083950716418c8229039286241b498f93071ee24a047fe4f718de61c5c4df921d239a3dc404d80c5007a3bec0268e2aa60f13ec27f90690fc217a2715c9c1138a38ac460807aa4730a6414d822104520a441cf839724724c1c7d3523983d2413c9ae903b03b2010c0f580c50142026c91c8f67077a0eec7f790470ef20b3c02787a90fbe4134423932d8de64c3298fc7a90ef14c1e1aa84112a2e0d7a97cc1a708314bd6809839b073e401494fc1e91f41491e3d48030a4771ae43718479104e1a340e59212a04f141c805501d8fbe1de27d1c6b9104d1dde3ef87769e9722346b8c79906a93156ac0871a94ff29dc1488a7f1ae23d2c0f781dd18aa491a7a5d2f9052a4c7a6b8c2931d1131560f48d710dca3154149901c9ae30a4c7d14c558dc61b74363829100720a4c8139021073e30ec774826f1a121414a804c3b8bf60e7c01c803d018a0054b1d84fb03161f0cac3815a9673267c3c24a7f852229dc7438fff053e40140f481ef03ba3e8401b92130ef61b1c36e86e30dca4034809900904d20e7c2fd823111e623d446b896f02b61f0c0c584fb0a0a4bd4773490983aa242253bca7505420a4c8074a759ffe0a6c811438f8bf600e409f87f3071e48ea529c737252128d693384bc93d712040e08f4a932b524426f498385e255124b3c98311c64a7a443cfe904ae3ba2008c06b00211e06aaa81828afb4c4c33d9306821301bc2d5810882834abc31d410b907219648ef928310c1039e04a8d5b012a294c53d8a7926522cec10881790a4605740b180e502ca35dc0738d73029a031c8f3847b038a4a9468e83771a8e360c44d8687113e36046bf8659106a49a462c95f9100a0fa408581411ac613a42d5857b0afe14f429f877f1ad6496c455868f0ce621b496d888715a256344134141a3ce11ec529814d02ca02546bb82111a3a351c6c1868714f605e4291815d02c629e4072889f1afe226c6c095f9254a0ddc32c9269100a31641f4810b283a20d499480e71ae6031c39589e9034e3bfc1aa81410a8616744f593928a8720d42bd857d09ce1dfc31d84eb8ce6496a0a0c53f018635aa085c983130a1c7449c92650c0102565298165012a35644508d7c812b02540858a5314da29bc9948b348217228459f8a5302f2084439b8c3b146902564ca85af0282025445088a7266226ac38e8a7f132a294c0b2814d18521e0204ac1410efe03fc08580e7042205e42918d531852195caf8883524b619cc04a9392828326540858a53029a08440bc8523018e29d40a08c2919f105062d788a1114e4c5c9919331135226ac4da898111a215fc2be937d0c4213ac3328543028200d40844141897e1b5c266896712da22c440a87f3028129d64ca85af042205e429180c714ea0c9cafe9330828305044564a75932a042c529814d042205e429180c723ce11ec6a98d1d1a8657c432b85af106a314411b922b1222245c489871d117624e49b0857f100a188430f886107be0ee24cac0e71aae22846ba410b94a60594073821102f2148c063810b14ee29d46b89329167217046ab9331136a23449968c548217169c3228a5302ca053410881790a46031c74292a51a3a30a4af883770cb243c49e288a1113a29b46ac8cf91aba4ca459a8c5100e20c8c93488050c022654467810aa4d320d493453c582f257c48788a5302ca3a1432282110a46031c6b08a8126522cfc62e8697278a4cb29ddc659240720d490147818efe33fc5408d871afa1e0432c883526c23614402920391562172742c67f0d0635f2529ce8514a6356a742ce8514a7294caf84e8594a62f8e6c0889b1b05294e6148179042219640da80e70a4658745f19594946b2a04541895081cf084468e8a352776195c10881790a4629fc073920314da25440da9481010e20d401785f7258928d69dd84ed0cae08440bc852314fe039c90191e7038a28d44a888f9036a021c01785f7291a18ec1dd8835290128d69dd8657042205e429180f114a6347453596572cb229ac10d8411146a20d411b8e852589596610d8fed046e28d2b2bc3e914694eee53f965714f229b44508a8094ff05e453d93bb14fd595e10881790a46039c90189512b2a57c4b28cd811b06593e44d8d5aabe357c444c8d612c83229c6c35595842205e429186592b1f4c440da55559322260473a537b906a4bfa98ad37b262954f641a9300a9f30344a50505da3124172995c7110b764caaa66c81b103a331aa47c4bd0d3a3c52a26c06f23fa12ec087510589964412a21c40f10c13d2e1fa8dbb82a23d2a6cccd991b7536d63a6854e9b3336644508db4a84b195443253f98d4e1be4413885ca7a7195496253c18cb202b405a93c1010248844a893c382ee313a9e0d31d037514e632a85389b87) (q (ReplayFast.packedGroup 6 0x184630885a7252d184666e85a119b515b634086968ac355ec73a44d38dba1f443ba443b8096141403c93810e35080e28f87308147080c05195e101f10f4668c8d37114234fa1e0cc4d18862284623428b8ace49aa141c6e1261d09ee1799408845318ec1e594f682ab1bb438b89bf243a0b4c4d2413d808a486c4bb4077809600d4369850102ae040c03b409984c60262088c03d0252026c98882f902b2548406240998de6141401a86d32bd626943ae93fa807300e43e140978eae0a441e882a10daa0a6c7ff80971dce00f4094811106be0d543d482b9036e026404780932622012402c8057034e06c431d8fe7044e00dc0508c5704b21bcc11f930d11f621144778231071610441e0900081431f640aa4099807a3ffc09481b705221ddc1aa82b906be1ea41e884fb014203140ee81e92b5e04f40ac8fe71ebe054c8069631013106de02a81a10115056617a9632827b00f410d8057267606840d894f7077a0f2ca4681c7005d028627d8fff02520a441aa82b906be1ea41e8801d0142026cb1d92f31ebe06840d381b10132315c0a98fe729ee09f41e5863b222604f204cc7d90a36026431d823502ab58fc18a413d85721ea4386813d1fce054e12c86f3009e4ff209ec2f30fc9044613d82a105363ffc04b8ee7025200f436a875707a21ddc1488111044e00dc1ca8153201608a409e828b0aaa055447a896f09a213342fc84fb09fe208c8068855199e024a0aac129007a08c4b15826d1fce4034a118057267605f4047852f036d04f61ca8037027a08c4b15826d1fce4034a11933b244a4f8a09ec8f311ae1b9c1ca8037025200f40f781dd02aa03142b0867d0ff2209c2fc8159027a04fc800843b238108a614d87570daa0a847ff80971dce09ec08881532016089c1ca8037025208a4141843518ae09b442587c1046223dc4d087150dd61bcc3768fe72022015c179824c85071d5c3bb822903de04441138395051618442fd8282886b4f8c293943301250a0e43d8d7c82a7089c094815304520e5401b803d07a21ddc1488283018a30ec00e828b074b14844ca808c850707740f785510ace1574145867d0bf615b44b688b311ae40040ac843b100204f41be4153844e04a401e83d10eee0a440f781dd02aa03142b3855d0cfa1fe4aeb86df02a6315a0aac1ef016602743fc8153201a4f5436f95d682a70e5401b826d046223b491e8a7f08f2400420d8435240a0e9480341118eae07a43bb409785361d5c3bb809705064a7a04bc2a105363ffc3ab8097051600cc36a82910222054c1af84d302621404805415382a6404c46a885702a9134e01986d506be0d5c07f8117026222f47af900b04ae055c2aa8fe723d20bcc4c682872021054e3d487d90fc64044805887b0e76055c2aa896b0ec104463ab8097051600cc14d82a11ffe1b5462b826f0a0a054c11484d3117a20342a8875f25ea04444228814901b141413780330daa13344b789cf11ea271468487170e361a7c4068760917b03fc08b81311ebe402c02593ed02ad134e150829b1ffe0a443d487c12ca6402a0a9c75718ae054c04b841902ab3c7c41141538eae025c145850504de00cc14d83d10eee211442c88510f7e1c6c4e088ef2ae207a41138e2b071601348008fe7246e0ef494a409785360a847ff875707a21ddc14884c302aa054c0c581ef03ba07a4113818d200622f480986e711aa315c3df8419012e15842b380bb0cfa402c1af83550ff229fc28387e5104e40043c784d3071629c204bc84518ae00cc148960d09f61c6c04b89c501fe045c460807900963d7a46ac857083122f6150829b0eae1ddc1e8815503d2089c0ee81ef073e22f48008c5d05221d7c23c843b0cfa158462948bd8eae1ddc150829b02aa07a4113943711e622c4476923d073e04fcb1683a3117a21eca0748bd8eae1ddc150829b02aa07a41138153031a400c0c58845082d05560f4890882a70a6c3ab8777253e0a6c022803305423ffc36a875707a21ddc148815307160e7c1419001202629fc0f781dd02aa027433e804b0ac23d7c08b80c482ab29fc91b821f008a130c03381ef03ba027433e85612c1a4fac06284fb0bf2045c03d88bd11aa055409e92c325224a8c1de806494ff10ec23c4153808a00cc0a98230921309bc1358257201a0264801415391e623d446b88c102a613ec0ad85f904fe137c62b8567204d0a0e13d818d072a09ac0a6806703662e1a0a9c07b0016054a13dc29b2005025e42292750dce130c3bb822718ae4fac02285f9103611e420d80c5012e1b3c3bb81ef2c1e00dc1e88a7f06be0d543d482b90f1e09ec80889770dda10ec389900113820e2c09f939e84f71b3c14d906f0e7e1bb414189090e2508a6809829b20e10446114827b108e04421e8ce8705363a52145d06105364022113d3bf1f4104461138d6d167a09ec53f828b0eee07a46c083170d0216ec1e88111119e26bc34893311aca47b46bd43d184de316a145c2271ada2cf4148822914fe1de43f0828b174a402c14c904a851707bc0f483d11b0249046bd85bb05152e962dd8d80902b1b64282826f1a1223cc47b88b113422054350871884f709ec3bb8c5703de2e9262bd00d053641aa5d2c2910eee07a4114822714fe315c3088ba505363e848048d690bf61d742aa8d790fc6402a62bc6e11d2d2e967d986d9062e) (ReplayFast.packedGroup 6 0x52d266ec2f123b5336e100830129dd33260b99342998b026ca7993929983204c9b04cbf96ce30f40454cb784aa43ba656c67d0aba25da620c17306c63102655c65123d52fa60bc9324974b0fd40a8926e9737128ca694b99909a3db2594c3e1116d2c9610080f894a348c4ad8407f8c82132c2cf84e900fd293e1ec823505c929361c5908a93b709b47fb49cf819e4ce4aee8fd092db20dc38f8864925f24bc8768253212d24be12a8265210524560b7897c907b24bc46e480d9e2e094c781477da0520e1481d4415a3c6113a1dcc915139e19fc1dc841514a2293c075896d101a20d44f48cdf0efa20144ed8b290d2217044d489ab136a03ec4c0871d11a220f42658ce3149a235471c88ab17363324432806f1e2a18a45f48c3f1dea339ca7c8cac949b1dfc3cb879919ce4ccc656477d906a10544f48cdf149e294442f95df13fa22ac7488b9b0f2e1e643be83ff19ce32b41908a4c93b70ee448a80eb101a20d420a896d13d2337c5278a5113b627f44558e910f2e1e643be8cb719ce32b419083f3149b169c87649db900a0ee44e780eb12da2034526847b106a10541da8b9b13b62c9466449db900a20d49808be913b632da592c41b01d632dca4a847907ea276c81d821317d1293641a80eb149e294420a8ed9111e4dec6568cb710da144c664847f1172116c1da913507ea2e6a525c6df120d273e1dc8ceb149e294420a89cf19ea20d432884e510362e924e7c915114e03aa492c6812af124561dc8cf0917b00d46e148158f1a1d521dcc815122a0ee20c4c023005a06240e346119026054498583e512490ee666d877d197e2c9420a83b924e2195442f883509ca273c45e8cab149a292c455879713fa1f643e88ce50c220c840754611973233743be807319d233049f180bb19c218448824cc19e4621ec7904cbf882a0ee4938865519ba217c4e78b99117a32ac5268a4b01fe01bc3be80930646336c455879713fa1f6467285ab1e3932d603784e901a216ac08792790afd30ee4328651104d28d651a91fc97cf20d432a948310c90ee65268a4b106a10541dc86a70d66209c3288ba590ca22e466d43b9877203aa4f5d09904d241f21dcc77d139e2e6465a83f9117a32ac5268a4b106a10544b6832108d227a466e8073077243a4748913b04b2424ca0b8f2c877320d4289847924b6223c121849d0efe1e5c23d83b8831f0fd40c749cf99b6205441a84152bbe0ed436f8659117a24546558a4d149623544f48e9111721df465a95850f2e1fec4e78cc513d632fc0be83d928ca018cad849eb874608dc1f1836309d6422a4e7c77d195610541218cbf09d603ac11b83e3064241f24ccc48f2c4d25ae3478572920f20d4210932f111d22f648a88bd082a292c5268cdb0f32205446ac83511560ed245ec91519b6235445e8be691ab1e642528421102922f645e8815902a03aa45ec1f3266e1e645cc8a4d1496105441a88ab10ca03ac31e865113d5105645e8835082a109c46a80eb12da545c77a8ed92aba11ec434886d120e228422f8be70382293452588b9197e1df41ef847906f232d41b19123085209645d24907906a3b6423d8ef52a2e33045f481c12642238c4a29495120e32da46ac8bd106a10542138cc5122a33223e1d07f1efe0b4485d4415917a1df41ef8415081a090c23c80eb19de1f0caa78cad196e332422d847f097a256c07d94b917d22354112818521ea411c33d83550242083a3e1c8bd082a10340758cef12da090c23c83df1142273c5258a4d1956541c662847f12d61f0c674899917ce30ec0e089f4933320d42518225084243d4337867b0f223a44424885c8f8732d498587c3133125ae65a80eb0c7a194442c89eb19d2128c4b54cef973622845cc4415882a22f44b1c659081d105645e84eb082a32ac6568915914203aa275d41f09d6539220ac8bd106a1df41ef896308f6105471c849d01d61dfc4b683210f2e0ee44508cc117d2339c11b80d5122a589a1dcccbf17ce339411b817518760b9448b89130d4622ec49c81fd077224a63328928882b258c45e88350efa03ac253896d064233cc4508cc1199208dc20a88890f2e1e442078479292a33bc65b441581d6228420a886d199233040758479292a342465b4cf38efa03ac19084a7197e33c4662823708be33cc92d886d08f232d4684c379256933ce41a88890f2e1e440758cf1198a117c65f840f08f232d4677ce9d20fe0d8c7a5908d042a2d4cb014963917a1df49bd80eb12c622846778cc492c703ac9bd93a308f2258c65b4cef81d611fc9bd8cbf19e208dc22f84792139336e4b680ea99af17dc2f88675132d333e184941e93d732d46628be713d633a2658c3c3283d05ae01f816a995f069c93a853698af05e4108958f0a45314e32481732b4d24ee928893b0a8924de49b83b29877031c06680d5164a33943cb94c723ca19dcaa14c398352066c31d4ba5928e24e41d94b878ba62f925bbc5bb19ad2cf63428b7693eb27d425e48bd917a03aa53fc1c1234d29c6324806d064616bc068810f1196233c4c089af2771273e23494951961269e32189ea92db25b467888a919e525b644f89a692d7204c8aa4963998233242419495195d242603794eb23f923562518be8917b205440648b3897a30e499848159142226c677480d99e2229c67a47c392c612f23c0c1510f01)))) (q (q (ReplayFast.packedGroup 6 0x188e1858622910f1b54117480d9a7e33f46998b9f137a366212dc8871452097412d880c945728ac12c8253220d28ae8578269210528a61328fec93d728a44f5826504da4212514c25304b232da511c6a91f45285e36a93f493e343941c58fc29337266c85982cd1ef1266e16382c51f3917f61c585fc92f325e47fd82c11fcd25e616382bb202124ce8fb8639234922563d288948e5f12943d280f1262919a69c2925d205907e606a848703f106263348189108a591a334c189108a2afa2b0c6392601155e41681731335062633485610aae06245578a9d0e5e126c24c8a63145e2a2c0ba80d5156e21c441a89f915b214fcacf88e7130e529457892fd0b3a167c9a48acc8e5f15840c48a9d26f6155a334c56103122a74a9e85568ac3155c54889f10312155c5348979159633a45648189155e1dfc519856114561cbc514456199d215845638645159206245578a23106a21c4499456199d22b24557877f19d219a426186811e3e1a34a34814d142e2a9c2b08a14942f1a0452d89a9135a26048e58e7525ba285c539861507ea49ba52dd2931142287a334c7a914b626044d4856d266219143344a5b8efe33a473a955b0f32296a519ca99152e24863228e75130224824bcc55703122abc53e8aa312f22b2c52f877f155e20d497f847b1fae28ca565ce7714bd288e2138a9892f3033c4bc8427144527c64f88abb11422bf2551c557152354f4548818915452a460c4953d15212a5632a85369523228454a4a7d94fa2812543c8a1140929f64508a1092f3033c4bc4a6993f2062452fca9511422a8a213c835084d295652288a11475291e52c88a114d128ce51988a1144d28868078ff905a20aec7b78117204527e643884c70be6072c66c49f18d761afc36186b50d5a51ba4ecc237063241d24bdd0d3053e42fa4bcc0d114410e8632b9464831306242ab81890742229cb234557957e2bd21d0cab703122afa0e3c4a3044a0614b1441898312155c1d0897915861a0c50a8aaf0b5e4a4c4da88d101fe006c011808b147601b47898a8712f6296400295171576179c19e8655021e071c0678a2692f70344acc497983122ada4b3c30b01ed24ceaea8a5e925b287c0378ad28cd32b9c6748aca8c3713a42d393b68c17339c1c693bc8743062450280bb03122adc5558681155e24b455385a70aae28543498ac310d60e8451381c1252626a407d8669253a1dfc23d8420874306245618ab715561a04557892d154e169c41a8557142a106c35d80290d6a008c7a68213150e24cc77a8a59051e09441d0875f017203aa1d0caab09d2130c1d0945d13e240241698ff2874321ac261865121621a343058a6f100a0534231836307ca0e8430d888492670624543841b005a1afc1bf8ac315562abc55b8aa70b4e1aec3568abb0ee6177c3ac913106c629ba496c1890d761afc36186b50d5a33a42bd4921935215b241ec6bb0d7e1b0c35a86ad28c229f20f6d11b0736334a0edc1db03d9155e41e855703122abc50289210326289a490cab70b5e130c0e0817509164d4c78f8ab2907b19640c485f3098a519454346138d0214fc2d786930382033c4b38a470c2625e22abc1890aae2aba2fec3952051155e561855701762aaa2bdd4611575155e29f8ab70b42130c35d86bf0d861ad43568f1f156651848788abb02f23c2c5138557154d0ede41a955c831320f42bd83b703122abc2618a1b124214fc57c949d1416227c5788f0b159a167c2ab8f1f15c9155e34485ed09961904591897b1322155c43d85fc924306241db8a1b107a15ec5578ad90176282c0678659038212042f984c528ca290457c8a8b07d20ce422f89f4907b0edc0c48193143515ee51783b7876e2284519883d114212040e088a90af624849a9816d21e115ee557859d0b4e16bc2bd8acf28ea2832490c4c31e3e2baa41ec8a10312287a30dc93313f10ede4508189143e064e0bc90f083130edc45086490d7e1b0c35686bb0d6a0624a30883515fa15ec77a8ae3152205cc1f5861b219a4cc44d691cb03260544541461b95220fac2618651150642c456f845b06c620140a683a1107a4d8a1dbc6bf0d861ab435d86b5155e0624a3084c315e2186c57c8ae510d6117c32890b10d1a071c402860b14f620d477a8a55151605341fa836313b2298c0b9892d126a250c4c083b7076610a4212861f05a2199416985808c372be435f86c30d5a1aec35a818928c22bc441a8ef515c62a2c4de8a7a8af72abc2d3859d26922b4a0c4ccef114228bc677889f11422abc57881890b3a4d2456685ab0b3e282c05d8ad8831333bc44f88a1155e2bc478a88e7119e261c47291cb11c60704435818b0052008c0c48ad9017603d45058219019e33ac7b585d91599062641a86930a7e1a24490897915ca186c328857b03120354a8b8a6299df28cc78a80fb1352070424086bb0d7e1b0c35a86ad28c2062c557802900462be457e86490ada2b6c05d80f51422033c677456d8b4215b2677caf901fe16bc52389cf04322b6c56985d91ed533ae0b780cf289933a62ee934892d7130c263896a95c7128c0148023030a3d3407b961895bf130ca354aaf955e2b7c4508ae299cf4ef41c58f50838f20e40c281c699cb1afc36186ad0d761ad4a304ce38ce618ea3c5c73b0daa1d8c8f193f48f1357f434b469f8f121a7c3c54cdf8ede) (q (ReplayFast.packedGroup 6 0x3ac2005c3a900ca002c0538e86801733f400583a71d460ea42fa83a30bee0dfc2178ea7083623cc4a7824080cb019411d830d824e3a1a11dccfd0752002c1d38ea30bea0e8c2fb837f085e3a9c20d88f3129e08ec120cea1096a0a7c237423b84aa33f426f8eab007639e4a088eb30752002c1d38ea30bea0e8c2fb837f085e3a9c20d88f3129e0bdc186835480cb095467e84df1d5600ec73c94111d66013c1d4800b074e3a8c2fa83a30bee0dfc2178ea70836087c479894f11da48f490e82350c5e18cc73780650476090408181011d5a3a1c75083670fb60d6c186c29105663294758424199d2114a11dc5f30bee4a42005ccfd09be3aac01d88f5118223b491e921d075209541ef84071d4e28dc186800b1cde0134120823b0dea3acc52f8e79058a3a8415787d906b603fc09886a094bf39bc7558a5f19e63a8415787d906b533ce6818cf32445340e7378eab0c5e189c75685330a02041c58b4a5f81fe0464350c0790a023ab2005c30d14be3a84681823d04761a84005804f06d239e4751821f19e9340e1628e79154633ce1008e86861b0ae411e823b0dea013c759830d1cf1297e157812906aa0ae417b823d0dea3aca51bc6310c663abc379853b0482013c7378e7919ea522c51b44079d0e33f426f8eab007623cc4a088ed243a095425b840703be39fc679818d1cde049c67a8e79009e504429d823b1d663abc15c82c51d421f641ae47199cfe078474344df91ee268447a88c104aa17c402284df1d5a340c75793e304fe39bc27d8033009a297c22944df808a17c414585671d5e4fac26f86f31d6a13ec42587189a0717c49208eb1008a1bcc3e087170e2a13ec4258ccd1d6933f667e86c70db2561475a4cfdac5600dc229ce7f089b077c743441d8702570c75143a98c6211321b3c23507be116433a86730bea17dc3188633057233f422983db1d520dfc1d48ea3047a1074350836699fb029c17b8e7928023aca67ac03d0be617dc04d9558994b12dc6524cf387be18c4319821f0436522c7518e99074e29aa678c2a305323ac2677c6270cf933ae1808b2499d3095c0198395031a50ecb154ce784ae32c2143c1030aaa0a1a658c6f5280255bc3c34c5b8dc6561256fc3ff18b5278e2e085c51c3d029e10082f5014e048456f9223094e38e4318887113c616140e581e50cf926362f894c0814f048410082f515be488ca888499040204844f18adf05ea0d7410c817d0ce616249118bfb014e2634437886d13c2522c65896230e16026c4c14cb1843205f457a86a723b6521a5fdc023005203ca5cfce39094d2cde320921695cf30bc4508c34878f0f141e38ce295bf048417a835d05ea080409089e3166e298c2a680f30042029c56f883b107e100c5734b879c6a22847174b378402048417a80a715be100c4f1888d0cee21b42c995e109e6009c1ae8ae78fca337c1aa4adf93c60bd4090879706b92b4e56985bd0b722d82569cb5d0b8a3872531c6351116164a2c6c83f1076337a2acc62f0b1a19f2086c5b71e8d029e100812105ea278c57387e30fb232c4a518219173e15342c694ef170e587c10082f515ce1f645cf867714c604844f187e31962031c5c3853d15a60c5c0538adf17f61a14b2894b7266226ac4da895911a2156408684cb166d336e44d8d8099b316ec439810c99a73914723889b1be92e7e4f18ae70fb21f8c17a812104022e7a5fdcd771af614245fd4ccb8cde2232658c547173d2b4e100812105ea278c57387d9170e32c23a9c75315a60e541cb8fe2997737a42658e06996f37bc2658e0c970f528c2f88219292250cc32b8b870fee529a658c12105ea080457387d906aa32c457a84771cee126471c882308224f840f64cb18402048417a89e315ce1f8c3ec84a72a2219dc5cfc09b2bc1029e57387d90fc61f7c4f182f502420804392871f014d2dde6d48d911136369a2a5cdf91bea22646fd40a78806029c07995e10042152cb1140a7804e029405388750eaa588a57ac01f004a03ca574c8a511363612573c2f502420d72571cd7d0996359a56fcd551ade226c6b64ad387221d4a532c6f51371298ea8884a6931b21042534449889e221c8ad44478892111a143c1570a0247a44c6828694b32964193833f1a6d2966596832916f1291e523910b0f7e443a523c7ad0f664422228c1d108a12836aa580cd271d28165238a629403280455d8a5906562812500ca0114ca0c9c5064a0186520cfc500447588ea08ca4b3c09b0232162c02e89668e7b18e439e48c985b22322567cbeb1a05036e27480da94b700ec52d46d7814a336a1c7c6d7071d01fe342807e902b21bc40a4acb8d022dda4e7c5ab139d262e420898a82af1b4c0ab4ac9871a503a563c1332bcd2afe0678fd6935f17dc4d748cf8db6233a557c3091961134e3a184d29547044ca7840398dae00e23fbc7f72c112a661818ae88807131c20140ab8156548a3a0c0ab0e8127ee34589fa952f51c40c44a91a8e60622075c327063a03aa545c2fd23b61ac49fb41c98e9e072253ec2a328b5036e32080da935f18cca444403ab4a06221fec40307f9233e01d84d0919720dc37f83b490e7232c46780fb135e196a1b8c87306e129ce259926094d31b3c01b938d0455297e0c6807a94b71b6c665844e84f7015c13d4a338b6e170c3b24a29808a49042b7939b1975) (ReplayFast.packedGroup 6 0x39e4081804b0066011c27d8203287211ba101c30b00ca01f4750834d00163a9473786730c62080a023c06500fa3a841a9834d024a3ab473781211cf2040c025800b1d4a0c2c14886730c62011c7558501121a080e12b8e992882223a023c00b1d4a0c2c39a88571d6a1b640908e791cde00cc2f886e104fe47cc39880471d321be473f82571d660e7ca08412180fa3a840908e6f061601f475088af1d32095c019846f11da487420e88f7243e23d44b781251d5a019414886730ce217d42f985f10c5e0d743ef87d91d623acc2c987550daa055cb1b880f2b2e3aac2a8919a824b01f4750830b1cde00cc3f18203024a22bc74c82570751080e7378e7900960c2c03e8ea10fc600cc032829106d60d741a08e8708de23d446082031d56101c27d80c30bd1101e01986750ce218bc319807b14b6062c2a882190bca083c17b859a84071f8c338862f0a3e1b8410185e70df2166a1b5c07d08a63a821a0ce6f00fa3a84203835c861739bc757836b1d5e39bc019826f08de23dc4d086cf06163ab425a83411d650c2e1858e6f006609bc23788f713421b3c03e8ea100ca040c73c82b31d621f04af687171d321bac66e44b59d5e0c2c07f8e6f006609bc23788f5118201f475086750c661f6c25a8e79009601ec743818b0432083c17b835c896b01f475087db1d5e0c2c07f8e6f006609bc1d4c46f11da487420e835c861739bc019826f08de23d4460807d1d420c2c75983a900f2012c0268e791d321c1466e43a986d639ba185ce6f006601f475086cf04de11bc47a88c111ee26841858ead0dda0d0426e8eb10f5612d21a0c6ed0f661c5a185c50700f2012c0268e791d32337431186eb1d661ed438b407d9cde00cc032829100163a94133846f11da23dc477921d1342246c1a08ead020e01f475987bd02e20d1474c82b905963aa4a208eaf0d9e141ca02407d9cde0d0475681070066099c23788ef123623dc4d088f5131e230403282911cda17ac1858eaf0f9a141c03e871b114e0d2a185ce6f06823ab4083803304ce11bc47a88c10be21be41d4830b0436006474c804d00f213ec280827f1d550ea673783411d5a00cc133846f11ea25bc03285f10c5e189c75881571d561b8402284e3018652121a0ce6f0066099c23788ef123623cc45883a909f60dac75784df0fae159473c81010682172474c434180ca0a441628341068a1bbc75786f900163a94396830b108a215c10f889f1d6a2b2475145659cde0ea41b58eaf09be1f5c27d858b0e32179a26fce6f07520dac75784fb0066099c23788ed243a3acc0b885651d32040437f8e7909be172c3d88eb0875339bc133803308de23d446083671cf204643db8eaf0de20ea42e587d726fd172e7578e6f0b963aca1d4c7a926fe0ea2378c06505221bc23dbc267006611bc47a88c106ce39e447b89a111da487436794051d66259c74c804d0de6269403c832b0e2d1c660918e868de315442b38a5b1d551bbe3e38eb08d43188c75945cb8066099c23788ef123623b490e80650522002c752817114e63a64754830728811726032829100163a944b38aaf1cf23aa416494068acb00cc133846f11de246c476921d00ca0a440b88e990dfe137c75887b1068a0ae416691db1cf1137e36e87dd0e6105c6163956680fb041c13380330d9e1f3428383670e2e1c6c2e4807900fa172c37686f10dde193429f817111a626142c044dd8be213ec2828eab0aca137225ac5f50be21c5c38a80310a0a211475a93471d5511be032829100163a9411786d90d9e3ad41208eae883b0ae417c82f11d66502c74c44078ce618c412b94931d310dae2f8840682d7069c0b5423b958e3a1a090c1211d0d01963398631111e223403282f706ae002c7528065047619cc318888f111a201431387d50fb23ac4757885d155e21ec4238ca304b23a6211dceb518b60ee4678823b1d4d09062fa85f10dbe215c412422b83563a1a032cea104763a9c14f83b88017002c74c821b04763a9c20e8ea1096a0a7c13282410dfe0194477891b04560d0415c836b1cf20b34759846f061717d42f986dd256508ae750822b1cf2017475384b528260ae4185834307531eec759422b81fe04040828e6f1d5a00f402b942a80cb1074750826504763a9c14f8065045608b41d486d51d61090620e8ea104763a9c14f824108df0adc1dc424184823a1a1d4c5f1007611ba120c5f124820ea47378eaf1d56002c74c8057083a3a84132806504763a9c14f86cf045a23cc4a0803d024e077c73f84df09f602340c5824089bf1074750826500ca08ec753829f0d9e08b447a896f00163a6410d85f50be655a401c8eb31d6a1c1495e43a99d5e1074750823b1d4e0a7c2f883a90a0a11be9208eaa883b08ec75384b700163a6420e8eb304f639bc382821b07be17d42f9862f0c62189c23787430d8a1b7437186e51d5e3ad44318eab0a6e212c2828dec88df002c74c841d1d6609ec737826b04763ac4753887f18fd114e09c8e86883b1dfc205c6732a39024601e862f0c4e0244045812b0a61101e27d85050a0e3aacaa68eac875300cc0328265045623d4460800b1d321edc1b38eb30c4639e21b3c04b020201e2120c84d0976102a11dc1e31d0d01961c883950e323a9a005c3df046a0ea40058391070210744d78ea7085e3a8a005c5f100161b6c36a8eab2482))) (q (ReplayFast.packedGroup 6 0x39e66cc8e6f9152227c6dc4e6d8cee496a3aec75d0771390641a8e3fa7ba4fa2717d4af0bc9344637c8864904b209468842898512496a70fc2371fd5205e251882504491da63b4881694bf0c6c52f4e0b8b3606226f9c7710fcd35b68e3863a8f6b35b445087b49adb398c4538e0c97db576c450889d1c112ec65d88df28ac315848fb458f90e2074424e93010b1e46b2567c089159d2ec671f88a11c812946a8f9327131118be12c8f02879702ac22343c987960f24528455980be18bc33e855917d928f64ff8a3d0b8228fa3c9c7932af92ea6169913e971f2e3c56f4b8997520fd41f08b889753317c1f28b8a949b29347dc4b8f87fa0fd41f98b8e81c31e5c10980e094d70fcc1f48a6a81c303842eb859723ca19e49ff4b5387fa2ec256fc3fd17522b7c6af497b9ada094c12b8da6852725ec14c8292836306c45a94df9873e439a4c9c0b50112195c4c993d92955370e02686f32705369e78c82991e1d1b2e365884709b9362686c82cd1ef510ee01a843a9a67131c6994293a1a60a4c87c4d7b9af20a6414f8ffe9af3401414990189aef13142638593031131b61dc85ef8bde4dc415190c298d7027c1464b378d0a2cda634cc6d18de31ac4908c689adb35b483b829320fd35b614f829920e934ce2628d3303111e3e3cd81890f1d35a6349950e9acb0b1483b4d338bae1652684c09f288d340e04b904299fb03948de4cf3812e403a678c6fb0e6533a60e092b92641337626585b32645333641a942493b733344ed8fec999b096412a9040998f09647944273a0763bbc139904c8afb21040c283db0afa188c1064ca78efa301c4a58ca48efb1df41c0839120552c6658f8b190eb22c82652cca520760e547d44ca587220e647d34c07a3a60e6c1c8904497f72fec58f85b916312fee2e285bb19152fde35386b127292fae33b88890b352c6e4508c5e8c1f13843074acf8cae4b82564c3792be61ffcaef4a5f866a0cb46244a37ac360e3482249e597d62b3c4f28489091e302a4f2cd89180926be0f0918c8b1f18c42c749a58caa20d49694451893a1142052c0a501ed263e367826f045d259e3ea888c926f136c49b8d16929f087454c944e9147228c68b8d37114a34e2345c68b24512506328863a9147228c68c88a71a79228e4519590926f34dc44f8d3a921f195429944db89b622844548d3e921b06249c887a6916b21b44378cc7272922c63a9814503d9218e79f887b1e75212e10d821d061d2096436886f194e4e523e6c3e306c6122411b89368f830f5c54447bd8de61b3c986446f88de3c123dbc7591c1d1ed644c8e0a8eab0d8c6cb472d9132366a304c6510c111c66262818915222fec3cb859a8de322746e346098c12207442e46efac0a46aa36cc62d096a497a304c6e10dbe1822350c67b0cde194427288650df2212233ac3d7151d17ee72687971cc117ae323863f1cc5172e31a88928b93005c047456586a60ee228fc8a117f9137e243847f17ed137602786f3058a4c3225ac6df10c90aae1eb9467055511be13790a288a7227c616444da99a534a20ec70309f1101e32993a08753226c6db436b9142301a1a0c48708fe303a186c2d105b2429a185c2b70bde0ee215ec8a91b310aae339817d081a19648ef8be711aa1bec08542419e32098c87d423b8bee47fa115c65924ed061e36a964d0ec905ae17e95f482b714840c34135859a0d12092c2ab0771048643d8762815f09a4765407d84be01f2048c5f50be64c6a032c3c3060e5072023c5f50be64af201cc90f13461e12005c5f10bee002c7528047007205ac73f40399d0e00e473c803702423abc367804700163a940d580910266024c27d80651d320964379804f08de23b447b921d134208fc38b82b913c90196023813300163a940d580650cea18cc057834f282a08641e1820e815f19cc318949306b902460058ea5008e06ac01c8e79006e04847578ea104d200f4093846f11da487403e944b1d3101f637995bc807300e4743800b1d4a011c0d580530242024201cc00b1d4a011c01c8eb500a600dc2f88041199a13ec11d81211d5e1b3c750826908de23dc12089a11d3250143504039824a0194148803702423abc367839f046623d44b7804700fa02bc755803909fe3ab409a8e86815f011c03285f30bee090474c821b00ae02ba03ec12500fa011a092c065052200dc0908eaf0d9e0e7c11988f7134223b490e815b1d5608ac0928e988483048475786f304b2011c02088f7134223b490e85f11d4256f473c824109c613ec29082030f9a3ab2120c6af19e904960908eaf0de609640928e79009e56f411f8ea10572491c1ae4125808e010400581251d4908ae023804100163a9402b822b0115080e36782590de61c5a0adc065052200dc0908eaf0d9e0e7c11988f512de23cc46b80470bf6056a090c04700ca0a440058ea50be24f8c755803b0db604842268e7f04823ad42fd839f046623d44b788b502b700e427d80930316056a092c22b29b10486186804680fb04cc74340478ce218bc33586271cde0c2c0928ead024239e4081804700fa1b743708eb10ae63aac29985550a022d7203ec30b1cde080c12b8e990dfe086c023807d1d420d043ef87d90579080e02381251d5a39bc0908e790206012c31786710b2a00cc2378b1b163a23d42d3950c808f04947568e6f0242) (q (ReplayFast.packedGroup 6 0x42948538f77142e112c09a519b85221ea4145830b043a466c17d82b90066469422488f711de487c48d91b521ee469c36d86df024146d60808344a34f0ae487b90ff089e23b44cf869f0aea062445a51a59f223dfc7cc8f8f233f113c2258a72a3370c2ca1f809f29bd048687e90ff22021cec09051319f2e44c443d8f9aa247113c47a88c100660d9c891807aa31f0a4418583bf20fe429474e90a7142e23bc48d8a73230f42747f78ceb86020464675858503ca075c22382b6a23703fc0978f67223640628aac101223544c67cc878b1f2d444e019915b226e43dc7c886d50976444a891d0e9031a40640ef8fc0a237113c477891b0db600cc09a92ab097644fa889c1012555443e01e8129036d0bb6176874f220d442e36d803b04ae013428095e91905441e1529340a20b094c15086d52c6e0b1c4e489cd243a47846418001110d43be02b8b6286130c2448649bf917a56043d5423f8d9e1bcc10189bf13824874477823f201b000411746cd806a1b341b3938128092e9647b89a10f5504de3f1852d026d08a60db808f0a3214ac1144b63807a04aca154a5b8aaa296a5aecb5d13c716ec4f14135820204d23d5c7ab28052d765ae85b916c504de09b85e896bb2dac2df8b5c96332e9458c8327067e31225d2c3212c0d1bde6cb8d17046e31e230dc61b07d64032321c6431749014637b8051047d237e3cb8e768b17162c46f4fedaa1231e470783251a2d32ee65d8df4867b4a64463433b86763fb4707833d18f10cee5bc833b16a93ace25287991d653bee01e94d89ce7195473941cf8f2e3bea076c1cf01da274c4a8866d28f543b6148835e96d316d45b44c1396062ee40388b8a97df2fbca0d80cd01aa2d425f7cb0b182603445f747558eaa371a71fc5dd132533b60398b60978b2c140388bc4815302a41474ce1906a582c71f4c1198221d6460e42b7856e51dc953924c8ebb2df45b4875916f11d6e3ad8e670eba391a3dbc7b71be91d6e3ad8ced0eb23382873c097209d1d6e3ad875f1c854396aaf8fa0a19b0cac1918c98a08f194c823918698e731cc58a8073169931ce037806d18e5293e1b08a4ea19741441699004a187226ca7350bf9cce34c699b8dde992b32541908d30a16743548a782cf214514f629e94c6a1630334067952e8c3b0c9c30e50af913630c26f9c34f1be53fce7f98b7ca1331cfc02686f505a64236303823ea10b0c6c1998b2ca0eb2294839c89b1ccd3dbe7b78b2d064e0c8458e506f8832188c1ed502d855e0ee2757d02d11cd335e18d88b697ff03447c249b98d024caa405c2571371160e33885828e7b202c5ff457d894615f2143c035050d19ae3358cd68c6718cc39e4069898a01a24c7c8711d5d1b66019898e8daf18e436c411b82361b5a0abc03502ad0a2e022828aa0db1e443c6879703121b124c4c59f13110286b1a80a082b304740ac4e2b806e38aa0aac26302a932be0d48caea0c735dc9784dbb8c8636ea830c2172781160e33685828c9b20d48c745578c9a155a0a9c6cf02a5028e33c80a2a0bf019c99a480b908a202a70dc0cf1c35411e3fd8406a08715dc16f8cb0a05b261c7fd48eb91d63fea815c17b0c75309625288b497e734b45f980d11849187606689f486df03ec1b7861d127d07e632281f89087210caba50278b1218ea811c8a11c9516363cb85d71c7216343f54ffb8a7e3fea034c6ad0d7e01a280ec4a50f32037c7595013898a131c70548b5916a4842808d13f21960b647c5460f8c1a183a40cc4851031403e28a808ea01b0fd46a3500b8312175c6bb50098ca22074392885ca007194442e4fff801e3bfa7fdc59f25cd32fe2f88cbe9fef58148cf4ff3867232727f6c33f2a553dd64508f749f4717647d14fe786422e320afc15f29193f8e7f188a9114239227f1ce43113e391a7ebcbed1cb6227c72f4fd19b3234dc11b8c989f8716540c44fb98e3e1fb27d9c89f1b053a6674c8dda9f471caca9d4fa1a4261dd27cec77107710dbe349836e9d4f0fcc753478f863629d21f4c3e918c20fcc6a340698f1e131c03481889ef30ce44594f718b6e391a7b7c339064e311a7b6c0bd0771199e39586669ea3457c12c90a09e971cac32a86669d6f3adca72907c918f0f6413ec63b04fa231a7a3c86125062192794c8a11b0d3c8e4098e689e431e5c9224f1d8cc610a278bcfef05a24012789c8a116f53c3e4d5856c99fb467c1bd48959082128ca31420d894a08349c2818919f90836252889501e218e410642098c5618b41044f0b90de57fa781c89f1cd13bee5f5888c9df33dfc8da90ba9dcf12748d64eb5894a0c4a759c893112218e4b144eb1a602127431c92349d5f12740e884569d5b10340c48659106a1cac42b88b924d217d4756925c998f331c7f74ead803e05dc6594eab9d5640ea636c2b718d93aae25d90189437228450d4ea981aa169c9d5461b974e0f845d741f981aa186c0fc4719898e1c62753c32d09790826447867b04113a969eb830a9cff1acc73f42b185620ee2155c2ab24b53a8e8df925a87d30fa41f08c589d43227c5be433b867e0cec58e4e99913e377a74bd5f71a8d292e8ef83d728ce1284525822a9d2b195442e4e7f8d721e9a229ce7f08a5292629f80d51492188497e4bd5915222845ea4e87913e2f4a73fc8a9114230ca229c4531861378645488a11bc1) (ReplayFast.packedGroup 6 0x15a403a855121fa43fc39d87ad014a055c1a4816a86cf0bec223944482d7154487e90ff0e761eb405282911d760c2c04f81bd05f606340b54349898a382a0c6c6a9235a0a320b5c1bd05f6087445a4157852243f43d6873b1d760c2c04f8119026a05ac83f40a58daa4fcc50b4075a3e601242b4855d0ace154405283b9224a055c1dc85670aa200cc15091cd22b6012c08086db031a42940b8941111f624044b488c100e906362b383b90542456c2b485510db60b34080804b07720a8476780330616027c0de82fb278e12cc1a4891d23c247a445f823100eb134403a815123a5055e2ce811902ad05ae30381bc82af0ee489291f30616027c01982a11d9e3b44766915b0db604d48528171120623ec4b484cd09fa140c0de817111fe255416380c70772027c1808607278e1ce42a084b3051a4b9c20d8985092612440ba83b111a504d60b593f70ebe074492640a58186012203cc6d528310126185818d00920ee40528f69026a43e487e90ff21f6141c01986d50f5627044e289691182055c87b8045299203fc6e18079237a012c5458f7e826b3da48928033054245848b381070a0e1b3ca028dc3138a46f4460836715164732052c7e70616029487f91f721fa1b5401990fb00ce532402180451f8243dc28287ab138223bc4b49437099e44042fc9613104502961dc912507720c2c1509167014a3e5c09a915b008a4804a6441358a0a1b32052c6cf05420464a648043008a3f848ad8505280a38ac0268a8b237901260c687e706160a4422591f3014a04d48b6916322d21b5450b81070a0e00cc47a88f711de4aac6e188c11342246c25984bb214e01e438b834522a644fc02486eb05720f0c1284135a3e60a4488d813523e60a443ae916122ce141c36786d9271650123aec2910daa285c47b88ef1342246c539878b0522027c05c875d0ebd1e2e85190a10a0e1eaa3afc2fd2a891d763ae8107229a080482540a5831a0a4422591f30fce0c2c05280b9163e04043c5916d1f323b4c8288a1719d623bc8a9891b0ebd1e2e8f98171058e04d447d921d189223bc48c830114e61b648a7444ba1fa43fc87d8a470daa1e2c50b887b11ee44044d087ab09f61414b0690f6814b0a440c687e7014a04d48b48f990db2012c080803311ea4144460812f11ae01e209ad1f311e63e5c8b3813508961b62479d1f30daa285c47b88ef1342246c09a8f9522621eac27d85052c1a3e42052c30b013e046447990a71da60bf402e80a501e61614828896fa1ea3b9c78548f3a3e60a440c687e711e6459c36786ed0db223dc4d09405006213ec282916f2c1a456a479c2910616285c477891b14e623cc74e918691e7046418587b185fa1ec23aec34b1eea1d723d8cb1918f50636185809f031a23cc4b78ca121f243f475d90ff0f5e1cec3d8496f809a0a4489190f921fa43fc3d78033142e1cec36a86f511da23d447b899f12de230490f81572c6e43dc14184fb00f216943c15123809a47cc88d916d22c6041c0198a1711ea25bc460815700f2457427d8282a23705c416388fb243a23bc48c8345020e285c8b048f3831a019c1858ca121f243f487f907f0dfe446c1488a8b1efe0a1e479828721ed446e01990f9142e23d44b788c102ae43dc14184fb077e3dfc025810300f132860c691f30fd6266e6508c99114231ea479cd77013e1b840228283246621d4a6491af0be204ec05590f486db041c0808f92831b06341b688f321fa43fc3d6873b1d760c2c04f87b18c0e47b21b6c18d05161ec41dc91f322360db44cd885722464496150916ca24705c447d88ef054245bca1b91d2a2370a2c3d88119066e0c2c08c9611043a1ea44818575198a178418087271049444e87a90188c0f1bd415c8607281543d60f281d70cf921d610e8875299d266e1dc804d046a43d47cb899b22da456c080940100661b6c480921d2822230448c80750692062c2598413278e413c1dd81df224a0e2c7f050f585420ee2481c3b9054245b40b882c71206268c34f48f3809a0a2c18582910f623aec87f8033089223b490e940119063dfc16e90f519d640623d8c29111e61f1c14888f30f62444c7cc82c5236a00cc2258448a22705c447d88ef142d23ce8b68171006649ec22447b185220c2c019844911da23bc90e891b02e23b4c3af915319d641423afc4b305860d0a0c6d19b031a0ee43d890fd21fe1eb43af8c8a8f6347cc0c683b923fe46f23afc75f19410db68f983b923c647320c6d19b0522444c3d8829105160c2c37f818d21fa43fc47987ad0f1621ec1b69100831b47cc37f8291061602e458f810122620db40c6511386160efc8c7907f0f8e42923d8d07f214a429c3d891a691e70a2c0c690f71efe43f487f87ad2236012c14590f72246235e27d85e8831b47cc019844911e6235c88991551f16469446c8f8707023d9c0c6920583be3d6a0c6c18d2c2947ce3e387bb22d9466e8cd83b90f520c2c8de86ff23fe47cc8fb94c90026545c12751ff87720c2c54591cd0516040415091e323fe0bec9e384b3162a4806097904ea3ff027c8dd943f288251141de9200a3ef04bc80c51f39d76027c8f6d01903ca06f28f1c03307720404150913d22da456c25d82cd0db60d2448e91e104620e548e9cfe103be413a8e6cf7f05423e5a8ded07f054242928cdc7a90522463c8cd91a7a0fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ec11f82c322a6046c82842c9822600f4267416b8aaa296c5b585c11c85035e8b182fd02d5001e01e830b1aee044c3f591f3000e035c9ea83130592459c852823f09f6133a189c2c70596427408d8fee85931b5439d93d50f5e014c089809f043a12444438001006e0adc1648301062603d42ba878713ae267c90c8919190629cc84e431381e2050c5af8fbb1fbe13ec11f42c98592349a15bd15f21423f749969275108e459206bc0d722b6113c477891b14e6454408d904e81af041c03c909f22ae0b1c2258301059101e622785550a064282003c05302261fac6bb91f30616027c17e83bf01ee15d406b82cb056e01e436d844f000e23dc8b09167134213fca0242b78616027c089875f05fa00f410e8053005e0adc189816b22990ade185809f02261d7c10e803d077e0bf4029802f236e0ee41a186ed092623640e681eb056d124e01e91e7028644d40468fd909f60e545344343a29e046c82640d785fa312203cc2fd02d6455a003c73b089e23b447b899f243e01e42aa915f0dda1e0a001c04923e600cc79b8f3b1e7a001c76b82cd020a15dc1a2891d1232478446288870002000c06b40078066001c08a8eee800f00cc8f980491e6e3cec79e80071e0a1fac18582fd02d63cda189c2fd00ba087446c83c3039a0944a4b936a85932cbc2dd8d3682d72fec58f90cd1891029627f8a5a800f1b5439d86f5058e44142488555110e08b479a8001000e00dc6418edf11f649d44bf899d1e7e201c3b14049809205ac0248033014a0b22101c8770fe9029614885690aba159c8f9830b013e08741508ecf1e76456c01e812b00761b6c0de80a50692076402b91b7195a21c4a6741d9a39a0a4404f91bd0626504422394cf051a32b435486b903b23c6caeb8fce814b0c2c04f829105423b3c095856722b615a42ae8551026a46f40529167040613ec98842038db600ec266958104050b260ab8048820f01e44e489cd243a47842278887213e00041638c82809347cc019830b020e45b48928f3d0daa00f409580491f320d0c3f391690592429c03e88fb11de13f2164c057074a457422788f711de268448d849305720b248a985e909f61c5c38d86eb109a09441e1913e89271d9c8a982fb18910d0e14590ef0a5a4574853844f058a23bc48d834309764144249913e809300cc0838f3d02560c2c892916d23e6012485386cb0bd213ec296852122d2457430382028d9700cc08384951e79012602487b0820f00cc083812f02563bba083c0330616041c268c3b9299200f4238c2a11e7511264d1891e820f0a448f980330616041c23887e709a222fc4608f97214a459ca0086cb02a623ec827916f09f623bc0ef960d1fb61122460c8bf0f5e124427e48bf858e0b347bb44fd889e221c01b875d09fa14842f447af8dda1bd485144d186160a4423880bf09a23cec7cb916700ae0b3436787af227a022c0d5904e8f5f1bb442684bb249e270c1a144d1817e0a4404f821d09a20ae417d878b089e221c01b84fd0eba015c1d2478b91de124448d86ed14e6453a268c6d5052213442278887006e31241668ed71f223d6c02b85210986525c8c4475d9dbe1b360ef8eee89a31cec47688f7133e268462482cd1f2a1bb4a0284fb0bc615d43c14471851611c426886cd1f2e456c39cd40124f6113a366c2c70dea0a2c2488541889e221c27ecfdb03be4122268cf05213e3ddc296844f059a23bc48d83430976424c7f7849383564b3a238c28b21de3cd476b844f059a23bc48d8a7306863ccc25d82fb28823cb2083c29123e600cc185821d02e2041c79d84d10926429416383d106024544539891d1232478490c899f190611c4806449380a60a44185809f05fa1d7c87780f722ce1614367896f092607ac2f48fe109f6148401b940527161122268c0331e7612560298b630fcd041e1858033017e0a448f9873b020e1ec424a82b90602112c26484d10dea124444380012119125618591f30f621b5405f8291092a07ac2f484fb0a8213f485184d1280a181e9c5844e8a830a2c2968fdb1e0a1124281c6f5058e124224ac30b23e61ec405f849509a213f61638c4889a3427c7828521099f265498244958e760c2c10e81710522027c22788ed133e125478294ef038a0ade2c782b68927071410e82b703e2111c500814282e333d47384107852247cc019830b0fce0a2c024810702e20ae4180844b88961bd4248844f110e452c0008a73241a320a248c73b167223b2225d09f233e4272083c28b0e760a440f58fdb020e11220b8c28b017e0c2c04f821d02e23cd484f94ef0a5a014c1639305140a2544a3d41718e760a44227810791da267c24a8f05014b14b49884049877e1f9a019c04900661fac08380bb0aa243f487f90f90f5e1cec05282911d760c2c04f8171089606f634781bc889743f439d830b05fa181c83f4171a1fa43fc87c87af1efe040c03a41078092041c0b5d12502af030c1dc4107809202ec01980490fd647cc06183b9054245840838ecf0616027c34781bd057201d45458301214a4f1c0b884b3249101d68e69589285d00ce02485510ace01d487e90ff21ee1b5401990fb0a0a26fa019c075009215742b490ff0aa243f439d87ad014a055c7bf856721ee12fc36a803302d641fc37a9401282223ec4b4899d09a21fc440485f9197244020b5c0490aba) (ReplayFast.packedGroup 6 0x14b404981ab2031001e0248033000d01460248031026a0c2a018c0490066001c019805121f21fac0248031052200f487e90ff0f5a1cec36a8ebb000201e483f825904aa1bd487d90e927aa58c40db90f70df612fc01d8555030e1d944e489cd0d4a47a446784cd101213ec941910080f3012401e830b013e01446bb80331d76000410e8057014a022c047802f236e43ec32b8951291a05dc13694f7077a43a2028c04900660004028907f04b2095487d90e916c6014c09340518066012475d8001014a041c87d826d21d1012602480bb000200cc0288291009243fc1858f1904ae41fc13790fb04d643a403c86ff077e43f43d6811b0aba0d2475d809f203243d40c6887480a3055c024c03321fe0c2c0008f1904ae41fc13790fb04d643a437f83bf1efe43f4028829100924064097828721f1012637f8079009101461dc80b900660c2c000825720fe09bc87d826b21d243f487f87ad00f20efc08d80512031046e7bf90ff0fd643e40818577262a2dba028c1df1f8201e437f90fd051643dc02884210e6a0b8427d83652201014687e90ff0f5a1b5475d81d703be07947e08051024244044e691e12ca9014637f8633077e087436f88570e6614a428b9245031202ac3fe4033800200cc028811a826b015c01e809f043a022c04786572a42062401791b712a217dc0bb814b29ee2364a6940518616094c09a8051237904d613482a122cd046e019800104ce11c2024c2912992004ca69824e80670ee406183b9006647cc000830b04d20994129804902363ddc8519093214a4f5484f81270fd64284082855501722daa093c12b16c614b402c8093034e06ac2f094bb0b35046e185800123e601241328269007a015c05287e722d23e54057913b020e457c2bb81050172023c8d78b6e820f015c01e812b045102961858051a8461bfca0b82fb29a50126129826504d200f404f811300a6022c0249093035658f2024c3bf242a1d7c89d83c323cd00ce000803304ce3cf2019c001000600dc18591f300660efc13382651dae3cdc79682cd020a15dc03c8f3309661a7c2248346806f09a41338f38806700dc0198001000647cc185826904ce099479d8f391e5a01e41458f35007658bc37f8ed70daa39c41dc80490eba0a14a69942913ce008c429870700a20b848938232806f1f9c14580330002000c8f9830b04ce099479d8f351e5a00ec01b807985f6510201bc3b91dae1b5437f8037003e008c0248285048a0144119925d1e4a0e2c3ae4051859a1cec738821d11da23dc4cf921f0d3e1d8c2ba887b01563cfc77790f50dbe46fa024d4d3287d00de76b82cd0e7650a41d183bd1e4a1b3476f838b027e4774476923d133e11cc1b440338002000c185809f02320bf43af921500ba0efc07b824d030a02bc2c286b1051e125c4b791988007099c1298f04800300cc00090fd21fe3c643d68003052200c401b87eb21f201247bf95890aee3242024c0371aee0a44018803d1d76041c1854037852200c42a8803d21fa43fc36a8ebb0616027c10e812b0ace15742b481bd21ee00ec01b834903b2015c1b391b701ad00de01d84bf05720a4487e87ad0daa1cec75d8eb91d7a0c2c04f8135060241fc9e386f50f0a275c4ea91e1243247a48ea897f0462014411e84cd119e1d841d583af076219044048202806300f418594c9000f049c80c4003800200cc78c83b900061fac87c80c321fa43fc3d6800721f64f5487b85551915001e87e90ff0f5a1b5437680a521ee001c4e080310f56440427d960c800f43f487f87ad0daa23bc4bf8887024200dc93a8fc0800700cc0008f19007a43f487f87ad0e7604ac00380031efe01243f390fb00f2015c83f82df196208fc2ba84fb0bc501e636a83a50bd243dc27d8ba5089d012614590ef21ee1ce483f40078daa15442b38765082a43da001c03300023c64029812b007a43f487f86d5074a43dc22788f71342000c2f484fb0a5a1eac87d4003800200cc24a8f18800301e4892830b006601243f58001000635dc8f982a11d9e458408d8007017601d208dc291007a041e04f821d00a61a3c0de91b70602035e8d689d080f3055c0004007a2c204147cb400388e2055a000c0330616000414884d108e2049c150904e800301243f591f30066000c003800122c63e6408d812720a10006019804900060ee405c800723e6035c0009161214a3e5c37a810527dd000645f873b02d601e49ea87af0922221c000803702e20d1448e89192432267c64187870aee3dda03cc73b020e01e484f90431f2105ae36a88bf21423e4c37a804f0922113c4439157006e4f5415b40d7800e1fac8f9830b01ae45847cb811b820a2c7a06bc03d013e35dc10e86d501ae4f5408d816b059a0b2c7ca8f8f11b23e1c1618887045a00dc1c68f5b24ea3e6a161c6ed0e7623dc477921f1342246c4e387ab249e226c519834a82d7087404f8d77007a046c0b582fb0f16221c01b8b1f02e304149028f6682d7349c59785a50b6e34ac8d78d1e8237015c8af8f930dda0b342488887006e3f744a8808a81af00f406b811b02d60b347ca80a51f2105ae62482fb0f16150208dd15f22ae3e4c376844f059a124206bc0570dfe2c7c047808b282e46bc5f482fb19222f7c06791a4800f1fac8f9830b043a044c0b8800722da458c06b90a702d645749ea91690592)) (q (ReplayFast.packedGroup 6 0x1d04a2291bb0d521ac445581cb0e6638e44c6862b0c6a4f7a051c4cb1c6102864558050809b028c8b680ed21ae1cfc3f191611d9e1ea409e82b9069e515c17590a5009a3e5c2bb904319ce095479d913d007a023c28d852f221e028431d404d8572044479d8257009a08a2175d517285104f61aa87e322c23b3c14880bf027a42941698d1b07821cac12b82551e760efc89e413d915e1bfca0b8f971e76012c2bb8103119103b605187e322c2535401e80451e76456c2808f3b0fc645841a482eb05ce3e5c852810304ae01443958b1681470e9c17d87e31aee028c1a783b92c1e0e3c92d840b111a2244028862b0c6a20ec17a85990616565c40a866d0cf225dc09e94b281470d541d382fb0fc635dc18b80bf24b6544444688910462346ca1f862b0c7218d418680a3014e0d147f782370796587455194d901da2a24b008a8c879702fca4289bb082e2d4c5d4951a868b50fc68d830d04620a0c96493110dbe3fbc11b834516ed0efe049808f10a6216c8fc43a785f60d24174889086930a941aa42fb8fc619dc1a4872b17ca1c9c39082fb074e086cb07834f1a36203c186c30d214e41dc16c8f76874f35dc8df42fb8cf619dc3378751054a0bea1a4c7e305060f2c010821f0d5e1adc10d8019043a583c148834f0e66023c1a48a5d15ae281c56285c1077d0d26142834510ae0d242aa915d226e3cd488f86d50dea0e9c40543cb90e221bc4db87e31aee3a4433b805107960d3c1dc838f0616164c2cb863505ea224a1e5c05110e221bc4db86771aee0c5c1aa8d1b017e02c41df830b0b26165caf086290c6a13d445793111736224c0538975082e2d4ca8d913f05a6424a1dfd16321a60b641698f93115e4282186c3bf061a0b4c7cc4349a2c6434c89c90a119ee0d221dfd0d905be3dea1d8c29b21a10e3e14d90d2868b0d142aa915d21a23cd412b834985a60f021a2d16321a63cdc8b282d304ae21ec626430b9c4a0d142e085ab1c6d0c1614d907684a7075c8dc822c82373f8c6fb40319fc637dc6fd889d1be900060188001071e0ec4185811b05fe41fc1828f7f009e0c0c15c90fd0daa027c3a7884504a60d249bd87a30f4a0a3448680c30bca43e43e28b5f06da1ca487d43b18f32046a1b6c2592659046e18590fd0236072c1b6887104864f3c061809f1d76507c83f83a50f8a43e42c19112874b266c1e882371b310e3e0188001071e0e921d5c2571e310e9687e81270f7e43ec37c87c521f20c2c2c58f7f074a1e9417f907f075614b478c83af84ae08c21d5c5df0176179a1d2c30b024e046c45193cf1d6202e40618051019a114c608438f80021e64018800106db3aec185811b0e9e4f3c061879710e208b480c436982063dfa1b3ce591c06228472843459c3a388444c8e2284a70874185411b86161d3c75240ab90361392054c0ab079602a203cc25304d2428a018c00100f2046c018432f88a63062195c6b30e024fe208dc11b018602cc19584270f3e0a34185411b8176046a195c0c3279e0c2a08dc0c30772327c198832f023500c61a28001069200c2142d0a10aaa427a018c30b000201e419582ff0f4a1794142899b068e0ce4018833b84a64282195c33b09b60d9c454832506562c521b3c99b06460d1a1a5ce33114238b21a4c30b0e9e027c05c93cf084e0a321a3cb791eea2d5a1a2c07900020c2c1a280b907724f3c18193c70966385463c8331024d0d1619d8127068722a470a43139c2a384417ec8971c250bee04f821d051a58448fa42858f8e1f3c8b0407980020a1403c42cd8432439a150ce131b2e356c4de8e06850f22846b741c9960e228458240798002072415087ef0e4a1e343cb879906164f5c10e809f279e01e4a9e88710172079407c828710ae3aac5f78f6685431f5c3cb8189106a1e343cc88450f520c2c9eb821d013e4f3c055953d26f6090c0e580b9017e03e454c82cd13d20a8420781e503d65234aa442cd8f324f3c05c87d721210b2e87383b885934abc29142c3a55e083a15bc4f124650a865578447015e3b3c7658e7b1d3a1b5426e428581860ee43cc93cf0bdd08b60f28284839300043cc81c91a3608b4145c0b907710a1e3cb81890f221e34904894f104908b618d8319045907260008799014b029468d40798f2e06243c887990391014603c8050839341b48df88250bea0f2c0e44285aa8e43d2138c2711ef60aec7bb4271857e3592132ced7057e3c42122c98d104504161b68f37020a3b5a052c24506420292122c051064608b211fcabb047b2bf44508af0846723849494127824e076473288a11cd505ae0b581f084630294116cc79014a31fc44c8c7c84531bd484642039c122efc70b89bd1ab907664539074836f46fca88418d8942534a0c3c70b25dd05c680988aa82d716244f092ac827f217c92d883510da30ea09ac08f012619648fc41279c2a383a090c27104ba428a08dcb8116f222645bf40a58066326c4508ca280f301d45c188a716f901d644d8f1280a32d6c5ac889916a901267cb8f911eb63e6c7c3887b071d00ce44d88a7193900c65ab8df70b76383a003cd8905820afc7cc40018616000401980490062001c028907f04b2095487d90e900f243e43f590fd21fe1eb475d809f018606f41dc80a51efe562403a85771c9e58f40648eb51845029601e809f26220c04a90963280f3) (q (ReplayFast.packedGroup 6 0x95c7bb41ad84ae428203bc449089e0b2c1318077059d068e0d680490d1e00043f180c3017602cc1aa81a30ae61b84146c2f508424b2444941ad8092030c00080bb06aa0ee40598eb3027a0b320d1c3b90cee152499b828d24c60b32077c0490186000405d83550fc625ac060808f01264c44010805701de05ec02c81a304fe1b8421a85f10c0622ac67841a38092030c00080bb06aa0ae43f1896b077202cc34785510ae619c433b8549035a08c499b888d11220a34b1f82630346112412a913c8347068c1d841ad8e4a19646b641a3860a0e3c0d1829b21b1068e36984bf0f521cec37a85770f0e275c4ea91e923aa25fc3f8876110f60b543bb81ad0356068c37d8fdb0d8a133439286df0b820d9c8a084011bfd0b565b688a116a10556000804901860ee4059813d092d0266165830d0286112404c81550a0a3cea04cc09909290b3e8b6910b1e750b2e1d8915a84e7334c2d78df1114e38ea02dcc8109fe140479c40498002016c024422fa83e093400e82432351054e12c8f948287111c8b3405b85da1f643ed87a90f321e5c3c8805b04f6188ca0f824d038e2104031822f078208c442291df02a614e48c4814304323d9c777904d20922f6c21d422f80b61e643c8824d00c6007ca0f88410c4609ec3cb82ed0fb21f6c1358aaf111e19bc339867b045e050c42081c704e6477c0a98219132d09ce028830b0742086477781031ecd08be8af826f1e6d016e3ec805b045e08c441a89a510ba189c31686590ca2462437482730252024a139c7db152e1e443cb87990f1a1f643d48273022e33144078291237e08b426742738f320f043cb878d05da1f643d482cf09222224116852304e60d4c1654273846221141668272845f1e5c3cc82ed0fb20adc094961d06aa02c46da822f106a269442e86590125016e3cb879905da1f6402d8129007a58741aa80b11b6a107c1e0823105aa20d42688f171ecd107e094803d05da08bc41a841f0ce6137614284d189a206ac1da44d18116024c73982188967069c1da441f883e43d4142441f9d3a096476542859fde0964826422f9a364d3416782d504b2124444490f51fdd016e176805b02870d4c09682ca80b71f6415b8231106a21143cc83c10fb62a5c3cb82ed0efe1ea41aa8291016236d4259880f272603e4b02805b00be4d648e082d70a724fac26888252166050c3638fdb18d2107c14288f7045d0a1690f89a10e2a1bcc142869889a30adc05384cf8462211413944b3856e08c442283c1059e124444482d521ea09ca16ac00b1cf60b4474e4273a09a3bbc7f786f304e50b3e16a8f77059e3dea16ac2db05aa41da24bcf3b092b0a6c788449387020e547e444919f1e427416890ce88e720e4339808b012619545b3447184b20d12227c38f22c109ae227826b04da3ce2237c3fd171e0fe45e0444fa27609bc7964415a2d2435416c8f94879729f489e43bfa19e0a6c8a842b7877e11ba144ce771e16496a0a9c5f10ca2003443240ed9cee0a22026c42104610126000804d0fca1ea409880ed00920ae41a783b92c22583ca2b83cb04c6093c22482b7007a023c27d841502a6111a127c18d05de2fdc12742b784c6112402783bf0462211415b87bd22cd0f2e1dc82f102220bd421082310796112e12c8449860a4292223c29b21a910568b3815321490efe12c83ca82ab45b48b390d71e764294367815486ff28345fa42fb83e23a4c665426384c63e5a024c001009a1f94098804906a90ade1868263060a0adc027869b0d9208a48b442b7861a098c182804f265a45a479c909921a9098e14d8f7a809303b4000804d0fca04c43d48291009245b48b390d70dda098c42282731e760d247cb82b705b2429412c83c084e71b3c13794490db1098e1188d1b04de0b6479d83491f2d012605f8001052203b402687e502621ea4024884504e60adc18683c124b6108441a826305f619544f48519221e338a17dc5e1011e01645f54263861a2e5c1e5873b0f5e1b243c289d713aa07544bf92070e260bec27d837f1052098c2828f11257e3b5a15bc0b1017e04c415b941523be4cea15bd01324b6108473b83bf0cf6178415b865507a2129a15bc65504360b0c95783d1001e092c12485370d4e20dc15b43d190720f0c43242dd9e223cf416c8ed684e702c402687e502620d2421082dd014e09f413943cb9e72095c851437f90f6218c137916a85af17c44a04263a2b23cd4131909e84fb432c7f74273998e0f02024c0b1017e0004076804d0fca04c41188d1b2c92102c16b830d04360efc2f0804910820604139852b04f901262058001062e092c12494e50d4e1acc41f801f00c213c432b851d103e38e420b837f25b22d4c024951b05b244fa139c3a70436102c5cd884103020f0c13e8657043209ca1dfc3a70436102c1df9511108206045f5862904f90efe007824b107e073a1d3c40b29a6224c31594e485af000468d8231016202fc076804d0fca04c416b80a705ba331c1a4d3110ba658721a2d0a304da424a16ed41d1736260a16bd4d3283a0b5c98885d32c650b5e5cb834505ba0b5c83b4345a29e42741318f3285f71cec36a876281db03b400042eb8b362a542f040ed854a027c076813d85d24cdca67889081db01343f28131069101360268353077204b4873804d025202d4056835106a61f8c6bb821d220e) (ReplayFast.packedGroup 6 0x10841898126807700cc17a804d069e00043ef8111056d00ce1868033126e0f0400087e10fbe0b847a8803b0aee054c7bb403b80021f7c3f08f51007634a42cb8e6d1a3500ee01d813d056e228414281330356024c9228d2e8077345c689933d248a343a019c001062a00cc0a1803b1eee39ec167825504b23b5c7c58f952c7e1b7431b80e32c2e12ac29786fb031a068420b40e39cf6216c31d81a1078a103a01dc26104c609841a682290066404c00080e30252000436e834d0076227c45288a900f61dd41738e68807700ec17685770206046a176ce4f1142395a130c00100660b2a114c31504520adc130813d056e0a140d58219093e103a114c033000208a407f82cb85660d7a114c03304520b2c094803a859700040198229069a038c165811b26de040a173c6b11d45046e094811a85971ee416540e38dba038ca81943484532d5c0eacb55113a2d6a019c30d00021f7c3f0835104523ddc7bd8f991f263e5437a873f0d9e096417387a90f0a275c01981d50e290b9e63c82e7162908a61a880010fc21f7c3d4830d05be0bb417e8229214e45a402786cf00664cb2114c7a9061a0bfc85090d3009e08a217fc7a90aee0bfc647933f248a32242db8c8485ff15dc45385c10d3e275c0ea92190e36500485142fd963a0be64508b2085db1ea41868c79162a0b9c85090d3009e458c114c73f04510b9e2dd85af18ea4cf463b42e1a14e09648b442df80021f7c09e82b706a20a140d58eb304310b2e2bb8e008347068ca1f4007800e3be201bc0371e3209bc87d413785fe04da132c2651e31041608282cb1e31068e37f941300c6068a161c25f04550a6e14d82c285ab0b7c39d8228859b1e6468d42cb86d243e2162c50518aa22f2161d2b111da285a02ac055164d01f6162920f00f909c613887c284bf213c42a924b02690906120825f04ba3ce2146cb5b00e237ba13fc003075504e641a925b05ee223a081c139020509ce3968d9c84c70adc130c13305090266476888680f7026403d41438286266a117c35505d201320d6c6c10d7a299c52b88a114c1068e03084a882b339e426a8d9682ab21bc43694608287503444f88a9193904de382822e807304dc1ae402b904e49c2000c039018602ec015835f000100e60158001009200ac06b8039000204de17982ef0841046e0d68f3682073fbc12b8eee807300ac00080390091035e093834301ae3c0c70840d7914a0bf2060d0a121a60b4c8b140998132227c4548af681332ad444e8ac08097170c569404986ae02e41ae4039807200ac00081310bd21794276804900960262050c1a110a24b1204cc02b0f4a327c0c68077882204f2024c02b0bd217942768001026e0124025c7a50842496c17a8bea809300ac09382310f4a00ec3d690a504ae3cea01dd0a704ae3cf201cc00100560ae401c80490236049c4cd82b71ea204a401e83470b4a16eca97803a809301248b087bf22bd01263e287c922cd00ee01588350816012c4cd84dd056d00e6000802b007600e427d8049052202e4864809905ee1e940c480770e52241c10f807b014251fc8b090d3229a44843ac8423154102867f18aa880ef00ac3d287a300020be40938051046248b406b82e100ee1b848b2916119ee00148ab836522724be47ee4099805635dc02581270e521c8c751807b95f62bb44508ab88097012c8b187ad22c101de2de827280971ee43e2916c80930004015804900770bb4152809f05d222448d694ce807300ac0258291017200ec01c87a516be45848af8f510f7e266a01cc02b00023da401c81268077012c05c8291005600041418735219200e417c922f0f4a1aac36f8b5f22ca42848b090d322ae3e4c01d9639073e0e347ee8145224100e615c925b084219dc17a859716be42848b1916121a63e4c3d686f50e7e00e495f404b80560004024c3b906be04b43bb403589ca0dc4207402b805601240618001017635c2015c0490176030c00080350bb225ac3f2872706aa012c015821b05de22d2025c21d05d222d2015c0490186000405d80350bb21f941aa872b0e4e25aca9083b901660304347844904624cdca8b83af02aa05642938eb30ae60b3433b85490eee22340d5802b24124f841e587f714d607b45364035809201dc3f2856701860ee405d80c10aa200041aa80a10316026417382f12962098c0a182cb092e00d40258505117a25c4461826f00f502660508049017601dc0608099011e040c32c840b106a47e209ec34508e2095489d41038092030c00080bb06aa0ee40598231027a112c0a140998092030c00080bb06aa01dc3f2856707721ea404c40ef970e229c44d8e308133000415b823108420ba417a809881430124061800101760d5403b87e50b9e06241dc80b30182028410d82ef05ce0bc416681c50585028602480bb012601dc15b80490186000405d8355077208c421092b705d20b3203bc04900021f8c4b580c3077202ec1aa80ef02aa01dc10d88af05ce113c1318103014101de02480010fc6068c06180bb06aa03bc0aa896b0772030403b827f0dc250cc99b828d01ae22ac42b821d0d7a112422782630796040c13089fe81af08c402881ad02060b3a03bc0490186000405d835502aa1f8c34785730cee01dc17a889080ef1a3c2b986790ce2062c061800101760d5415c83b90aa201dc17480d6859f)))) (q (q (ReplayFast.packedGroup 6 0xf0201cc00f0066000401c80450faa0acc1ac4045a79201143e9810500a1011601b8c9e8073000c0008033008a1f5401c40458006003c382824d00c6507c019800101ea1f443e991df020a14e4052804d026e071c13280450a0e0864825404d96c22d344508b64808b02f487d400f8006003c179901305de00cc10d80010566011412793b50eda515a022c00301d6003e03e82b90066000c0078231006e011402b803d25a252c432b80d7059a3acca8b87ed29ee041c1ea936d033a19ec17d4045815e3aea007c07d0066000c007804500ae102c0c6883525a2061c1da404580ae50b401dd1df25a1003e03e80330006086c000803b01ea1fb42b58037009a545cae58835022a003c33b874517d61a9c175877b0bc2490402280b1199a4a1c1238177081d00ee3cc807d006e00cc000803b24b1045680995cb1d4619dc372807905d503d60198001035a00ee01d810480fb00cc001800100fa1f7c3e887dd01ea0144082818d284503d6000807d0006086c3e8817080fb000400186ff09561b7410d807d20263a8a03ec6dd0e8601f202dc56b0bd100ce001800100b604c409480f526b604bc0db87d50066346c20a82dd04de08c2019c05b036e00043ea87a9000604c409480f5025e4d6c1598845074e39dc92d867b0e8a08a41e883c30c5200cc514877b0aa209ac1e08415022a0b72114c249094e018476e41b78002016c07a82b306ad04be37f86dd28261f7c398893d00c6243c2b794d081eb016c1a8800301d70bcc177804280b70004114805b01d64d6c00380f50fda04ac01b83c081eb03ac02d82291a66000c10d80010dfe1b740db943e81d7016c11480eb01ea1fb40958037046103d602d82291a66000c10d80010dfe1b743ee9517081646fca11888d027603d490440eb80b608a469980010006086c99b88ab17261fb409780ea80b708a400087d100061c1411794170fa609340318a290a6a00dc9ad879707822b5405d80b900b60a4c1dc422f8f3208a608180008197032c6fa41d58d621dea0c3c0570cb2472208ac2c522ba3e4416c90d081eb1d1c87a40cb81ea16cc2d08de4817b3e5415f90d480fb1c1410d87a5061101e6314863527b9000e0008003017a1e643cb811500fa01e43b7876d198901e600180bd0f2e1e6403e80010fa61f4408a880f0faa01e49ad8a97104a2c940c383c080fb000c00080bd0fa21f5403c879926b604543cb87d30f5209c45898c47188a16bc87c8f9322be0a4c85080cb0d9e01f4453836c823716942dd8dfe822b000c05e879900021f443ea811526b6044c03c81d4822b046c08a8003017a1e64000935b0faa03aa08dc003017a1e64000935b0faa1f4408d81d584e20f0205ec001017a08a416581d48453000c00084d30e86030c94440bd828602f413181d580f2050a05ec003017a0002081c0bb020502f63a19289017a134a0d6c34703aa3dd47504197822658720c3cfef20320aec802416b906a3a520a9c14724b904f632a80410a6104ce04992d10caa016429840ed8ca2206c42e4077898a131c7e1400381da01dc00080030e92050c03c82ad1e9d03b60008003055a03b2093c28906021082076c0010006027c0cb933729b901de0008003054e01dc02182e901da035a03bc1270002000c3a482a702660d44076898b00ee08c2099c7df1e9d049e0008003054e0d7c1aa822f000600041ba82de82431c64455411b848241fc12081211e0904462c98a6309e64bba081c0b90ef103ae05c80ea81eb37a42cf8dfe81d735e41dc40c1a412061a052cb2b165a228459940438842035a01dc56b19c100ce37186d0800700ec0a180330076029404d8001000601e436e803d00862d8c6bb811326225364297807b19ea00bc0bb86fb1d4612aa052c271062224da021c053284e09c449b403b806600ec02180a5078209c408a827c814b00041e0804d046209c408d925b1cee040c43480c101ea15ac052876f01d60c9c17c8f6e81d711ec088820112f102961dc80eb06362c52021c03b0066000400180790dba1f746bb80a50086044c13840a5800200cc03c87dd1aee1b7401d804302360c840528323140622aa08dd07f21760b4c87f40439a361c7c0d688aa807700cc188803b0086402c08c87ed046222ac5218a39114228fa021c03300760c3c23d8311000208c499b840b094a496c41a866f10d219ec3a2810300861dc43b780f50222046c5208b1d193a28fc6448c6f17ba3a8ca4e870b09e6323a08dc83511422c845228a43191a31c45f08ea30c261c2c2798c92822320d463c8a3918ea28ec58a8c6717b23a8c309870b09e631da07ac7a90fba1cac8b190a121a64c4484c8f368087026c1dc82930fba15ac3bd80c528ae1b8c02180f502d6217a081d25b10da16743f68d770e5628f445c403b80660c44000800300f21f7408181130075040e19d90f880f301e483f825921f500ee019803b00060c4402992d100021dc4988809b0ede0c3c15c87a90b3a1fb46bb93d50e56129478f805101ea15d497b821f0d82207c081833920fe42ec87f90f721c2440437a873f0d3e12fc36d87f3293d040e2a585bb1569000e13f800320fd00ee0198311061e0ee44bd809b00a64c4401e80c52a42129407a4033800200cc01d80e38566045c1aa403b80660bd401d80e303b2108409383431e05038e01d803305ea) (q (ReplayFast.packedGroup 6 0x10844d489b5018e11ec07d88d12b425284a3e8069140908fe0c484c5187d08a60c484c31e95075e02d8a1f00b6286c50a41bd89fe3d120c9cce5047d055622e800081cb0d7c87340c58972000202dc0c500b605544fc80e482ab06242e7879b1aed039606280c30036008c0168d0901ca0ee435d86ad0eea11e43bb40e5818a016c2618f1f28ce06240f181d703be030c07285cf107a1afc016837b0d5a209c7e740e58d5a1a3c0c485f31aee25ac3cd8fa0818b03145378a7b11422a0a062c4c31e3e1afc35688270d7e0624a33802d06f6016c07281931aee1674014801b018a130c78f8659098e1aec2f986c30d6a1ab40de845908ee07740f481ef04460abc305867d21e220d41ef8633061e11ec42e870d0452199ca308155065e05644a98afc84530a6c133822885372adc5598aa715562b0c40982f084cf099c57c8a111ef22baa133c8a114162b645668ae500e2204c59e422994aa29020dec1bd0452066c87842298d7e519c016837b03d906f635f9467005a0dec7e740e5803600b436180e517d1064e0c487a500b503ce7b082672035016e02d829b0312131461f80c306b5016e14d819308060624011802901e646c42628c3f00b6131c2cd84c5031230fc2f980290d6a030c0de83b90bde0774289822885371afca33802d06f61ad40118251140a130c00d86bb00521ab40628f1f21e2064c38c80f3080628042f48049107a209c32c816b24e214b40cd8fcf08ee0ad4111902f13ca27c477e90bd21020a6c7c043a795f216ec56d40d9842603621d0c2170cae0224a56439190e2072c26b845509363ed21c7c68d109247aa1c4c1732689036605a80d886ef0d8c1f289351286260462083b3084a187c16985810cca3c721bac21125490dc639b92ca86df1454292863a827b173c09e42f985f234fc3cb837e85f30dbc5888c3301a20be21b7c0cd06db28343cb8b8086d3371ca7e8c1686cf0594a3d42efa0be4aec7a440cb85de032a1b2c3971f4d0d7e53a829519e5059e32981672a510416325810486b32f2c06a8b9c8097012c5ae8b6116d22de2162c2c51f8d0d4e41b8d10869b0334a2a43498712437a025c9e300950d1e0498f2e8097012c71685b71c850d1605f951486872cb44cc8b6c85ff0bfc4dd43418a123022189d43d062607ea19dd3731b023c8c72e433183da0ddc3a942e98caa0ba218fc8370caa572218acc3d29b10c4e6858b49019a3032186c945247e293c214430ba82a276a184c6810cfe2ec2183c72b26d10c1630b892485ff05942228083236d0b6e1bb937524b909a643f8f5284cf0b6c7f44043808609a41338ef684db43cc136910c85fb252c8e081b905f7007c2e442f98f2e309a17acd752aee359a179c77f24550bc696091b3166d0b761a982dc85df562cac942ed8b5e3802175c97920490ba641b92ea85cf18ac41d93a085c317c434542df91322f0a167c4ed059e4bca16ec72b2a610b6670288991c050b3e32a927e859b0c64af141778b7605da01bc933006e4d62165c68516e909f605d827c82b7538c0ad403387e200ca14dc2570535012e07f804a858b0e44249418d831a537a076c83301d902ae41980aa80d31b0c03440778256044c03b80b5015a084c16442c38b4a2942156c71f1d590a9e3a7894e851307041b7428586a6163213fc4a1089909f6a3a899284f720dc939427198b648ea085c40d021509ae2338ea684cb095c53240e581e2062407242638c7240bc44742618b5e37c212ac5db0fd61fb438f8768849f11ec1a08ed91a1909367ff89e084930c7c1988c42848f087c10e898f152509065f68e06845f122c674413d8a8e04f2052c0a503ea06220aad1bf02aa2a7a114c68f24524a320eac4a323cd06de196831b189905de340878882e31a24442413d8f2e04c45318e38826f08dc84141318f2e172c61f412f8486103a08fd3030fcd038e071854482331204a47411589364e9a083ccd519f904161f694fa81eb11dc1dc40eb910a27dc98540e38d3a10b205ec17311f902be0e08dba814b128445a407d87d605cc23e8a3480c707a4441405d9ac257345e1405787160e7c81c40439dd209bc810403b961624ac5818b352a6a2d6a01cc5f121c900de9f89386806720b496640159dc20e2c79340078b62568a001cedb04b23b52000c003002a001c00082f101c50056001800700ba188c00a8037282600cc3f6811f069100ce01980d6806f005400180070c46017410d8307022633d477d93110cae010ca8b8ed90c7253da019c1131df6086c67a803d006605f416191de8067044c77d821b19ea55840c388ca802b000c003862300ba086c00a91db283a504c35386b5006e050c40b87ed023253a200ac003000e188c0c68003000e0c1c10d95610d4e1ad445a400f90825592003c003000200cc007803900ae001c13d9417282a504c384835d06aa1f8415380150462346c20a83a704da0f0c8084015a3be024c09e808a800f00e400780330006505ca0a87050e1200ec68d80070816537cb1d83a1002900ee0018039001e015ca099415006600ea022c0b1236e077c9cc4039801e00cc0008063008a00e4007800100fa0294082935b0fba001c01b9644814b00cc022805080fb035c022c00f00660004022806385660d52026c6a703a9011601c9013001e000c10d800101ea22ac01b935b000e) (ReplayFast.packedGroup 6 0x119c63f421b84360e541cf9044845317f47d283811f4d086e1b28fb6839b0ff45c78c7c83430684764838d1d8106861c083971d8903f600d92af2319030e863838b1f7902869c2842f039901fea928f2280571944a36956d0a2a0b5a013c67d19de26343189585096a208a010c2710abd006610f821d045208f4536836f157a2b04341801914260084512807b106a0a6c4c78247256e2a142318a5707ca0d8c0008479004e087410d821f055e4d9a013ca13150a05cc1098a0312fa56d45524021847a0064509822906de2af45368021029a009c54981e904cd009e03d8ac112a62a14a8b8a3914ae0fe424691c4804305bc3248ac10d0600844828ab10ca247ac402807b004e2a4c435846312a6000454284792a2e28e452b94b911c623944a691cb110a0654936875700e6280c16e8aa4804f20d432886bd004e072c71c887104ce1e5c4c684770a9e02ec2d4402187f228e200cc07b004208f41b78abd0cb22b0453686c100321abc015841b08c6000423c9271106a030c41389e9292100ae03d802b047a0dbc55e88df152500ae03d8021047a0dbc55e86590d821abc03f88f902ca00aa03fc23d155a00841b78abd0cb213045368229144a01fc51c817507c64b6c10d821f0e1a1f8c3958aa50c8a169c88a8ec7212e095c1d6862480ff08f41b78abd098205d4010822915821a0c536821d043628e41f189eb0e562a942d389ef125e280c3ee90b9051500861d3807b06f608f41b78abd147219642608a6d0d5e01fc39589a504a2561407e802101424d5207ec34f04420ee2010caad144a009c10d821f0042295c07e823701aa3dcc1c58f5680ff08f40d08aa906de2af441a865900322a941d58aad292208f4560836f157a29b436086af1562209c4098fad00fd0eae00c81a10d5e138411e83a700f60dec1b78abd0cb20f5c53686c1043e3f543cb866f10e2108462b95d7094e3f3c1a78512834308f41b78abd045220d41d3807b06f628e432c83d709822b0434183ab0be20f4c306885704a228940ba81a10f2e173cac4813d0262219c25341a1954a086c35b8021155a13e42d389ef0c76280c0d085db05dd0e9e03d837b047a0dbc55e8659074e05941d5c23d06de2af441a86c100321abc413885d134a1f8c3ef87d909c6062444643a7847a0dbc55e822900f62b0453686c10d5e05945588827134a0eaa1bdc07b047a0dbc55e837b0e562a9442b865904522b043418a6d074e05340b28ab119820eac38e89ab0d2202ec50143ab90260eac55243a7847a2a94560836f157a29b411480190d5e183c5588813074e02ec1d5c2f115510e9e5528a390032087c0108a03011e01c47718f2a86f708f41b78abd1472196411486c104361abc77f81a7034206ac41a885d104e0b5c1bd89df297e14645018aad0b5e28aa1bdc23d06de2af400c86b70042023c27c8fd50cf621c418789ba84a308f41b78abd0cb21b043578251104e20d442e436f847a08a444c8ac0861f02e423c4251842205e42f886530d1a101ca198f1f11f206d4aca885106dd08f6114823d018a229c45086c10d7a1adc357825107720c6c57f8479084e299a128c23d0452228405c8a0f0672290a11ec229114208f4128807b266e2a82128c23d0452229c450807b15fe4adc128423d8452228436086bd0d6e1abc533823d061e094620d8229114e22845408aff1462116c12881c1103219d2187c23d0452228454088a1061e2a841218a8e861f229c45083e11542099c438845900f62bfc5188fd5116e2b8211ec22911420c3c11e8aa086bf19fc1f080bc847b08a44508a81053608f411488a106c62a3a11ec29b047a08a44508a8f046e290a11ec22911422a0411488a1047a0a6c547430f843a087c4c7423d843e086c1f0908b07463fac108840e8453087410f8ab514f208a411e8af7061e28b44c7829b15362a241b1889b08fa2bcc03d92b714c20d7c1bd83b3126a4a6a1bdca61046e28fa1afc21d0436087c1938a0904264d92187caf7061e2a6c438821d043e072c22b889b15e6126c530840508ee0ee418d8499151208f4114807b1faa22dc56e430f95ee226c579807b12a62a243e095171432298411f8321147d0a6e420821b043e128c0c283dc84cf21c42024251943a2a8411fc3f508b6046211ec46915ed08a61f08a8907ee0fd457983d71431081644e8192816302c41dc4193832635fa0ebc6a72761064eadf8d5c831319bc9c440298036020404291b70051016e6b0805b00d23612093c4591166360a034c8a91b05016e54093d91b062a04016827d042e360c01680bb1ace35bc57185b320b900b67428d7d0b3a17742ed85d72662359c6b78d751356132c4ac898880535234948401b80365922011c5b32485006e00d86bb0d7e1b0c35a86ad0af6006c672823c80372a440c484c5032630fc01681d700522adc0c98229159a192c037805b0036008c046818909861afc36184c50d5a2b6441a8fd520da21c48098421153a031c9568ef309962b9453d82d707ea081453f8a2e805b282c014c0290d06016c01181930452075c35f86c30d6a1ab454b906d0b3a404c21080c7024e11ec9568a87252626a44da80fb11a256844508a27154e01a468e94c5140a09444bc40299422064c11f81d70c9208a402d801b0d7e00b436180290d5a008c561892d15b60e9c83690652026))) (q (ReplayFast.packedGroup 6 0x2cd42888cf90a2a354c28f8521906a56d228fc12718a2049c27f80e717462e6c3bf879714e2355a28ac1270a2233e427f8d610d06039c5d18b350d2226d44688515030a314419194c5018e128cb0c45199736071c11293090f2e1bba28ac1271ac21a0c34889ad23962e8c6a18c5318a1144695b84fe89773534093c51b0a2a049c213851e824f2284093444d8f321132093c41b0886146418b85150a42146c09384ff003222a425d81932b96545c3cc886f1a96101c99087ed09a61f9c47280fb0b3a4ea404c893913524cc434b929324ca35f43228bab046a359c78f85110181146628c841b0886049c27f88a10a2a146c00c84591152064ca8b818f0f32352c20381750fce133404c83df027d146628c8515914214ac67f812709fe2eac2968d5102de116428a84cd06423172296c51b024e13fc22c80f5063622a412188710326352c7ea83eb116e35d2295c51b024e13fc4508cff00b62cfc19380cd0a563544454883510e2064c71c8fd50efe4d2c6ba452b8a361964290812709fe006422c841b038227d445483df032625b441a92db0a061c94294c36f2ab9148609384ff090e1484292c8a119fd148609384ff0902146628c851f9142354228ec1e314ed1466213851a824f147428d85191152064c95b953d1142039c6a58cff1afa2eac221848307d6049c1458b3e824f228419381270b76055c6b7451d8a3614644548193256e54f4450845909463d3459f8b9b044a33fc6be8d510f2e0c9c23f8ff71aea46ac2d7930907be22ca28dc8a71e5114664538f2901ce006441a86512b82402424f95bb10360e9c836840f027d145e44c8d608a2b31741ff8baa8a272014a19873c8a0721040be80190cb21034226951725b61e3411589e901220bf446344ff97f2147c60042a185422ef2050c21303d2006426380a1061d13f630d8d5a8807100c9ac44fb977e2f5400843b987f231ea148c29118d50e461488390809b0a440264021852200821a2c345077113e6a3b83b885bb0b741dc4037852200da01cc2910071011602283b889e30a44a2b44e385221d6a25fc291097d134e6f983b8850b0a141dc433785220cda238c471077111de14884d288130a442894403852257ea1adc40307710d5e148874086ab0a4465e434f85224f3a186c7e907710ad6148925685670a4420442a9856a0ee2152c2a9077109fe15983b8817f02fc1dc4279854a0ee213bc29106a908e6148835a83871dac1dc418f869e0ee20b3c2910ef102e6148877a81331dbc1dc406b8ca209fc8f5401186ae0ee400880b916f100461ab83b91cce383c0c98469000211dc6ed80d7106a03fc1868c2d00222f4432c8c2923ce05e41088a59094636641b184eb06ba3f4474d907b0c7657cc92e960310ba005c28d813480230c3461680ff1cce0d5c1dc8e0f032611a400084771bb621ac57783f5031e34dc52c847f097a256c4ae895f126a250c4a691cb02ce36640b98363232e10941d984290c2e20c4417827904ee08e411b865f03860654008806b102222b404c888482cf383c0b38d1c831f383c1868c2d1cce064c06b883515da129425592550cde182472d818f00da3262186c0ff1cce0d5c1dc8e0f032611a400084771bb621ac06b883515da254c6cc830d17a208fc4d38a591cb60296052868d0c110c360e08e0f090203fc41a817d081a292c1558d3714b21dfc858871111c60c34473436190e223944738939247e0ecc1b084550bfe496a270c2192079134622f8000899f119c21643579c1e0d5c8398e6486af064c707846700020d5c23cc291084e11e21abc29109a21d6c3bc8e0f1cce11ac267950b0002035c9bd85130486496c1ab8ccf1fa2421a26ec29106ad134605d84d089af084c2b044d196f2064c7078e6708d6133c148950b1a6e090c6cc80e305c230b2071c48301c5133e7078ddb08ba0a4423c8000899b1204474893e85c354f406b416782ce090c6ed41679fda116c00081e71a6e11fc1fa8aed047e12f4616895d030a076438e8e651cce20d49858b9b044a396c3a5886d05ae182438182ae80571964206817d0372220c41a85f10d1a50cc0b3802b23f22074064836510860dbc17042279a060e5411340d983d6538200dc01b01b10e8600d83a0871f006c1c744c78036294a1b8c01b06e10bfe00d82fe868b006c1a240e9803603a2262c01b2765095600d82548987006c71f404580360112060c01b0181044600d81108983006c9da44bf803621d20a0c01b02810b2600d82c8896b006c75144ab80363092142c01b050912a600d9478893f006c40b44978036471a153c01b054d125600d88248927006c45a449180361a8213fc01b04fd11c600d8cde88af006c5f3444f8036241a226c01b11a9112e00d94cc8893006c957444780364eea21dc01b240510d600d90608847006c934441f80363a4220ac01b1fe9101e00d88aa880b006c4fe4403803656b2200c01b2c450ff600d959687f7006ca4143e380364a421ebc01b25ed0f5600d931c87a7006ca4b4181803606021e8c01b28b1074e00d81d28797006c99443b18036330a1d7c01b24410eb600d89508757006c42443a7803622e21bdc01b24110dbe00d91be86cb006c8db42af80361b12017c01b005d09c63be8c0726be3292026c04d26a109461f183fb1b35091e5c483e307e60fe45d6423d88da) (q (ReplayFast.packedGroup 6 0x1d445480e32bba1a4422180dd0316395408a8d3c83174cdc0638d2d1e42348206ec1f3000e00cc0148485099e256c07d956b081222a4221925b084e228417c40d3884e24da03ac409000e12140198029099e256c07d956b00ea228402887a924b6572c1b640759eea001a014c007066622847ba833300a21024ae59550800f10240148075000e110c242803308b2227c00884271faa034c07d895b210a10b2069d56b069a0d0a014c0d3005201d422181cb0746102473b8fd503de02ec0568db519de56ec207802681a7025c0034029805201d204bc89f002100a620482170cb2110c00c9255085e07a40f780b5082a00a40da4075800e110c019889b07c2121422c889f00224cdc69c831b01c6133c45b807512b6394407d87972ad638e4063928a807300cc1f0817508b21332003c039090a110c204849b012e004419a800702ce138c4529103027239a2003c00701762df2003c09700220cd42048443039600e4242803308b2133c40c895b12ba197c33280fb000e2564a89956b1ca6391c06387a525c5025e221841b1a6200e601983e1090a0e8c204803924aa025c447868d03d20b9a04bc33b104610448a24039831634ec18d84590066038c5be8443039610c406e81b901a6397c346865100721e3c04b82b51441034e0dc80dd1a760c6c22c803301c62df41f0848501a62f4c3219267099d034e69d83a30cb2327405d810309c6034a0dcc0dd1a760c6c22c803308120f847ea81b881bb062c69d831b08b200cc0718b7d08860f8424280dd037322dc72940dd9cd2076401980190f2e175c71c8a630c6a19b42a6859901ba06e472f8d4517a653d432641b980320f4c173418b9a760c6c22c803301c62df420484850d2a078410b8b29099e20645e98e5312b6257c33080fb2396568432180c71cbe062c73481d90aae1e5c27391e48317006432891eb103a206c1d8925a824f085c20740a18cb24b6a03ed1a303c206e2019c1271ab600cc1f4812701422e9c0be803307be01f40f481e3189d041600c843481a708dc26e8eb71d7e00348434033824e01f40198bfd1ab614540c98c5901a603d412188711cee109c1968d471faa1dfca828cfb02ea35cc74b80d505ca245c48986a3117624e40fe892924a1034e09380a1174e14540c9807d18b220d432c803317fa356c00c84591a9e110c0488d472aba05d44368379074e108c069818f0f321f9cae293d916760ce426640d3824e00cc5fe8d5b00fa02845d38515032602446a381751a9e316422c8cfb06421332048c8350cb2006452582ab02fa10348ef822b0a061e349ec8091067902860938d5b059a034c221818b024e028427e8d471ab600cc5fe807d08b221c42138fd519f6335c6b940d3824e360c0c580a109fa351c6ad803317fa01f400c845901ea353c78a886b0232238c1178317129a20d4aae886d074e034c6b183d7134a35cc40281052a7235aa082c86b024e00cc5fe8d5b08b21a24a4e888516761d5ca9840d38316049c05084fd00662ff46ad845901ea353c78a88e5239601f441a81050032557443683a711ce261c08c83170f5205bc8fe8b3b275a3db46b98d6b1ff639d40699356820b049c0508d4700662ff40b7818b00fa0414078d5b51ac50286093803317fa356c22c80a119f6090c6a78c5907fe0c8408c40a18a2a545c0c9407d824e5942019c1271ab611640738ba701422cec27f807d1ae603c467d83270a5a351c27e8483097a256c49a8033024e01f46b98d5b01ce2e9c0508b3b0a5a13f46a3817308b213fc0788cfb064e120c25e895f239647f46b18d830a2e14be4e986771fa914b60938d5b1b0601f46b985170a571e5c5cd45218836110a03ec1271b06049c6ad807d0a2f227c0c9407d824e356c03e953d17c501f60938d5b01422cec6c1807d064e33ec95b8cda80fb049c6a785171b06351c6ad80e7174e028459d845900fa358c29585211b0114ae093964e8a2f049cb2881850aea13fc05088390946090c1128b9b2a2e21b43119605293113fe0938d5b01ce2e9c27f83ff18b113fe09384ff038e351a27fc12709fe356c07380190746360c28b9619113612546c0840f0dad145e0938eb11a9e356c23e80e7174e0e8c27f80a1167611642528cfb064e01f425e8d6312b624d429083a3024e2e9c019cd811d2e00ca28ac1270a233ecc6ad44c784264b9426344ff824e356c166cfb303250ac6213824319f215146a141278a2213fc09382cd166a0ac46b080f5113222742048d5f26f6064c92d8fd508f61dfc55f8d568a230ac40938d61113254f46af42cd8562049c07a8d610812145405084ff1132357c7ea8427048639dc6ab8cf91a861dfc06a848f1332239c91f82cd18a10bd62d785c105e90ac609382b10977145c6af435b8c7e35a478742b1906a14440f9812700320ac45d18d61088622740c984bb1ab24024a19849510360e9c8ef84a705520d6a25dc1271ac222740c982b1174612ec28881c1061e2cd42818d4302ea122c9a985bb2a72355228fc797080e4eb2158c4bb0a22049c2958cf90a3e350c15893208a57144425d94b9056303ec4d48127003235842218683113a4a4c0c9859d0a56355c3cb840720c60ac43f6452b8b5e169c2d08b351aa635547ce82dc8a3f545cadb451188860a2c2884515824e56da288c1271ac2081409384ff01ce) (ReplayFast.packedGroup 6 0x2f4ca8b8b9d02e22f3c8048b8d07e627d430e80c706b22c143c9836f13d905c6031803300ea08fc0389517173a070424084590bda1a1c0b884bd13ea18744ad80c706b22c1429e8b2282e300cc03183f31719028603a8063006602840dc89a702e201c20dcc0712a2e3252050c07100c602840b8d5171fce2e72050c11900e220e480486510032125405084e5024b0eec21140a180e2046403a95171ede3c54473898711c625344a2883920120c5c0e0848100321164402881b074e41b49d6825524b61fb43f388690bba1d5c21580a106420afc6448c851ff6323a050c4591a7605c4692407180c6046403a841b000e07cc0198baf134e36bc01c815880c7001c031801900e207cc03a841b0142046432c84a700520562050c00700c601c408c865900ea106c00c8e792746108a038c24f000e018c08c80a118c221441ef880500ea070424084591686187419c84bd099a34144fa895d12be05b430c8621018e033c38e8c371b56056499f82cf1b4a367c2db8071166e142c4e58dae8143028409280108143046405086df109e018c03a841b03e6006438f8528824b018c0038e6e8143028408c406380c6046203ec40d02fa196403e4119823206e444d80071b72545c0ec4119837241d40dc889b1a7600cc03a84810372226c117845903820fdc30e8b7d0aca04641908c9c823300cc03a81b911360fdc00c845902322f4c10b812527b2300a0dcc1b9049f08bc14541b996f606e419c8c9a8373116403a8481038206e45bd861d1a72001c6db89f5019e07d47284235aa2e035a117c52100e906e601983f3193504964029433067501d603a8243024906de0f181b680c7078c03141b783d206ca0c5d5c707b1049603a8007006603d4092822118c10496450807501ea001c019822118c904560038115075236e208ac0071142025e4538dbc80eb001c08a8d8d012e01d409280911bc1049608a8097114e378a08ac8a1012f377c04b80071b1601d404890c31bb901d600381f30066006422c8075022a2ed46c5816f07ea110c6ef889b113e3774008951729fe342c6378321097a256c07d83132b3e159428f8dd2822b22844538075000e07cc0198459176e36346f08de30c920fd44209517049e3434638816f064212f44ad895f01f6472cacf81951baa01cc2978dce80eb001c08a8125114e2284121815900ea36f2092c115000e090c6dc815900ea0ea208ac12504860452092c007114e228445481250486366400380331766555c6de8871266e3f543218d071b5a56e446d4125848636ca08ac00700662ebc6d7816f2bca36e2071d2130dca02e203ac68d039603d4121818a8073006441a955d10da0e9c328840f25b5001e092807508b200e4453800701ea121401988a11bc631c408a8b4b067210b440c80e312b6258432f8d0d2bba26c43488799031e37541838dce824b01d401c800701ea378203ac039000e03d401983e102ea12141d181f3003211641b181c1223a254c26688e311ca239c07d88a9128a472c49c898713521094214919707660aec32e866310d220ac30b861f10621a5caae888d0b3a136c3bf87a52bb24d2c2c093d11eea4fbc1a5825d04fa4bb427d403980660f840ba848508b206dc1b181c100ea00e44a984cd26422df4193833f11c634ec00889452b9621a4214403980ea06dc0198039024a00440dc895317a506e603a8835036e0704019836307c205d4242845912a63c5408c88e311ca239c19487bb0f9e251449c89871a7610a48cb866310d2187c2bc888d0f4a394a03ac1b70066254c03a4125800e15940db81c100660d8c01c80f507c212141d181f30032116441a955d10d221b421483a7128e25249d689390d460ecc78a95ef046a0d6406387992afe049418841b7800e03d40198ddf00722ed41f08175120a375c44d8ddd074607cc04b8651106a03d400c955d20120dbc207896c8073001c07a8485074607cc019801908b200e46ef889b113e377400888350cb25574637886910da0de41d38423100a04545a48339085a2064071895d0cbe342c4a688850f32063c8e7411581ea0c3a01cc03312a600e203ac9311cd100e6003803905163fca014c7990875001e0dc8029000e00cc1f08485003211649ec822f1142045403a81b7116501d603a8007115222840dc80290032167415a827d04d50ad620485a70b660ad405d8e48856b00cc7ea8221192509ae00388a9114208bc204807500660f8422c834b1a463f5466b8e28845f110c21380748373116401983e1000e110c03a8485074608bc0dc88a1115217e46dd86432ba6199446d91cb100a26044af842d0636102492d84270efe20347ea89a51a5e4f44691422f888601d4003803307c2116420488a11152496c21384fb0f2e2e8466b8bcc8373110c03a800700660f8400c8459114204540dc8409106a495492d8427085e136c3468cd70c1257641d8881b100506e603a84430746072c346818b8ca20064204925b2b761e441d54115800e110c5f688a9114201d401983e108b2102499b925b1a6a335c2fd407581ae01d406ed337088501d622c8007114e00cc1f088a100ea346c18d88b71cb101d606b84090052116400388a7090a00cc3cb888d0c6a4794063956b01f6256c135842d0636312a014c459000e229c01984850052133c40c895b12c2197c07d89b12ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc3bf8797111635d465a8d6713d2590209fc10f01ce2eac324802d167e0a2400c839520ca4cc46b78d7d114e361c4fd8407027d0e560168b3f021e039c5d589ad2396314c62e4287821e54f428d40e190764614173402d806600640878371005a02ec143402d8066000406288a1021e084c07085611aa235d422e85a10aca00b480f405b80b600cc00082f58d0a07d400c8ba31ac222646af883502aa355c29f85a1040a2fe4a9e8d4d08ca0a2a102c16f01aa277497e88711a99016e102805b042e07d401980190002358444c887d1abe0bc432c809102aa354c6a184eb1aae31442ee823724a5081602d80e7021d016e102805a83eb33ec2928cf880570594015410f914230040878d7503ea5902144c2f50b7635ba0fac797003214bc73b8d671aa219140aa8b3f0222173c6b789b920ca33fc4d481f501f644746a541119faa19dc3cb90630222164a0aacfd50cee1e5c2eb958320c6044603c8110821f0a246b7815519fe043c05d8b3e821f121c4538d8701aa16bc1938b73139e21cc0878d7d1ace019c7d14155ac821e6400c8033084e101c6a8815509a50a2634085a103f633fc1ca80cf167e229c02d8d871756572c213929310d2354414489a8872f17744ab439583f633fc19e85cd2ad63544ace8d4a83f714fc2d0848701aa0cf40fd865b0c4256ca1c6c4b700010e2627892d0867321bc19c40918486024203fc5f900fd0b9e41a82e6830f10340c34381914e430a1bfd3d718d9008601082a886e3084c1b8429b8536127a1b3c68d06cd085610f87fb055d044e1e58179042a148c08981b484a7079412942ad80320ab2022c0bf0089044608884c086e7035414bceaf2b410a565f98b71161e0354598400b80160a5c14a829d1d7d0a5e75d82971d9d0db612c8f06866303fc1bf8a0d28a50a366398c1284d3218c43e8268821b37bc6fd8cb716b631fc146810c83db22c4198837303d907360e68ade823b04741ae43598fde160c3f34037893a00da1a1cdcb1b8e142460541cd88de073219fc1ed0c1607841cb838120710cf607d89a911ce261c2b6861525410cee961935f27850ce68dc925a831b46a40c64335830a054a15ec2bd10bd0b4e88890c505a64222163d079058e4372199c00d03521062194c9eb1dfe069c207431b982e42bc61742e985d22c22189cbeb0bc10c461888fbf071a3f12188c38b1bf10c360e296190c7615641b7870309810c1e329882280af015ca2f8fb685db0ddc4ad42e9800e2c52172c3b909f50b762da8de8859f00cc10c821a859b08ec0d042bfa08a0e3481442bd92c6217215ac67f178637bc2df827c81d700cc22c88130d0e03aa13ed29323a20e22135c43926ed09763fd95d684ab0e7c7d7424f849e3f941cb8fd2849f0e541cf9148823f00643cc837b023e545c2e3888c849b00641bd888d027e334211fcfaf071640c2117c84107b906e60dc913307163f920fcc4fb17aa22745e141d9a2ee0e34894417182e2384a0dcc38d073e3f2a0b8c0331b8e2ef46cb86111c0d056e0ad8b550b7a00420adc5bb0b722d5a090c0a105da2d5a08fc37b19510466349890a822b2f740038c78814302846ff85b116a902862e285ad16a1025e008820b1bed01d6003845280e3421c3e2908280d730840038dfe80c73d541c58f62807308ec73e838b1d1500a65868b55000f018c453802900e201d40198039000e35045eb823f0642328a003c03900ea106c2218007005201c40e0848103e600cc00c845900d6025c3cb812101420c343f38317047e2e845c88b0707e61872050cfd510da1e5c210884100320264238813f09e60f0c385409780d600e40038841005201c403a8033003202844d289e907be045404b85f12012206c24a906d078a0ba425a4115807200a40388075038212040198459047e27d45d080d51799028601c802900e2018c03a81c10066028411f8ba1179a07e45e340a180d600e40038841005201c403a80330032028404b90090ca213940928494814300e403a802900e200cc050868d012d028601c8075005201c401980a10ca2025a052cf5907163e12050c31700d600e403a841b0886001c420802900e2018c0e080330032025c40d83a710ca02842f8900920da1f9c1e48eff1f3a4f3437e40a1989a324c0fc8c86812f025c1908ba1134e34d204bcb91134e325a035c03900c622a40148075006613ec26d823f0642050a01cc00700ea106c01c809100fa19648ef822b0dbe561431b9464807301d420d844300c6229c01480710382120401984591a820a2c02880a50c39001e0318007057a07cc03a841b0052129c03880630382120400380190886341c04b8421092a1dfc3cb80991b5a07e455f8da305ba2d12014c02900ea106c3468443014219442f8806b00e2001c0f9801902b200e441a8799080e063c2268f1f2012134c3f68c6502b609340214029814201ac03880750836001c0198019088636cc4d38bb30cb205643cc95cb080e063c08f802881430454035c23502320284031803307ea01d424091c5029a22a44d380710032545c0358e608233292c11a40a587e60fdc65140a180c6545c5ea40719142018e08c8071107201d4019801901420044031823f134e227c1948fd7014a34ea031c0a10022018c74340a180ea106c08c80711072018c0e084810066006422c80a1047e) (ReplayFast.packedGroup 6 0xe5c0128033013a035c30580f50cde0ee41c4904707250096019809d01ae182c08f95171a36210407a82cd077e21bc8d5801f004a051ca09828f07b62224160902d05a50efe06b8397aa221e5c135c1dd03de02c41cb411f81ea00641bc925d02a609ac35586b30d72200400f8401023e06cc14581e32726081a0d9c3790ffe55720cbc19703650ee643691ab06f2007ca8b8b9b2812225204ec6df0032035cac28cd1104612bca6d87f70d1a1004446809d03ba0e5e0ab9536872b00cc0f481e304510b1e01981e900ad064630581e103210b0616382c1057642da1c9c513000e464216fcbc105be2ef21c5cbbd000e2e121c4c28b059d08be251822e859b0b34019422f830a08ba1c1c5912c31064e016819286ff2b9c45390ae86cb006421892ff092a18ac1588822857f0afc28e434995a232ca091c12325590cc6177814285ff00649518cae84ef09dc06e90ec839307241c9838321c107261a490e882c30874636403b96b62d045aa816103920f941988b0b12a6226401d8b4716b21a340e582fe86630cc45a3953d00a10cc60e28b4102c207245ad8b55113218445ac892b0d1a0bfe20786510be220d450181ad0c120ce4055896d055d05865ad8b4105fe2d1c0b0821112a62c2a0b0cb4105fe2d1c1b18b5b08c60cc45ac8659035a2c540008365161630a40b08b2b09d6497470f436588860aa45ad8b4708c621ac41a8b41140607cc0e0955d0f9a21b459583a7205a4de217fc33116b22d0417f81ad254a21c45a084271faa39dc92a8b2b17de03e458a8ccf2c950bfe4388b5504222c2c26c8b4f035a109c7ea8b2b16a22fbc0b4c33d1331004e346801302d2063a0bfd4331e3e0bfcb0641619a3a00945a092e502fe005c5a381c516aa280c5ad816102960834b028b5b06f222644368b591faa1e720b0c01f14060eb40b081c9166a18444954331908a01420c7c1f1272e0d9206ec0dd031e00043cc833086db12b40004361868611941a8cc1d1c3214247094341868236f21a6c67727ce0dba19fc45d08d62a82198d563064300b423382a685eb0bd485482571e890bd6137836c85870e242b7813284a309441f983f707c2318a128c25118fa0f9c62f42bf886e110a002c093051a001206ec0dd031d0ae600c8497081a0af2083c20f020e0cd2158c6ab297902be7068dcd015e3072153c46d08c1081610282a3870a0e64740429788d20a5a14cc2991bde118c6df429988d2116c6e7429788b62eda149c37f0e9e1d0c6364289813e0a9a12ec13906b90816761838b1d050806073846917dd07260e48b0283eb554c5ad8d011c2d073e6ce83f11785065635e80b883230cfc15f413f85261f24860410faa4e36e2084c34d17e2034461040e786622834588408b80aa022a033c3bf05320a8c86d405b8dc615bc12e402d80b600b40198019040a356c0738ba30c920a5c5fc81c5106a0a244d691cb00ce354c03781091aae1e5c7ea852b1126101c3378d4302e606540c883df029a475c0f88201039d042601680e71746016c0338d53051226d4468810f03ea03440844067851226a44c08205005a0a5c5fc80e71746356c08781f500b614bc6ab85af01a2019c31081730afe350c3bf8b9a80cf00b4102829717f254f46a68d5b1ac200cc000846510fe043c0fa805b0a5e355c06885af106a27a41ef872b0caa0a244d691cb135625644d489810d06039c5d18649032a019c0ab8d550a7e04fc2a184c9258d0a5e01680e71746081408781f500b60a244d480fb29720ac46a64289805a356c1028d610d06039c5d1805b0d224a4c6a985af0a5e355a073c205021e07d402d802d01ce2fe40668091106a31446a18545091e239c91f922b0efe0a1e5cf8892840b00b46ad802d0975043e0168d5b005a043c5fc8d610066000402d802d00321a0c44c8879266e1e64a8b8d5f1a9a350c20384652642122c0c784d301f635544d486130d22355c1eb8d52821f00b46b08899256e357a02dc02d021e016c5fc901d005a016c5fc810f006600641b880bb01ce356c0008d5905ea355202dc02d1ab612ec016810f0032016c0aa8d5680b700b4102805b1aa9081605d810e80b700b46ad8d61106a00cc0008881021e006429f85a100b6356434693d90c122e8c24a8205252611ec0fa89a9266e03eca1e8d4c80b700cc000887d005a356c087805b05e20d443cc83971aa504fe2d092de821f00b459a4101875a07c2078c067135625644d4898102020b0a016c0f1005a2f8a078c02d1b0600cc1c6802d01e2090c08740f1805a00cc07880e717fa13446a78871027e3f546b9413f805a351c2428c590066072c21381f513323a5c190836081e300b414380f1017635aa078c02d00320a1c0aa8d73106a04fc6a38bfd090a2e9c144829701e10a26016801902aa35cc06384c7005a2ff408780d5084e07d2143c02d050e07d4213810f8066043a143c13f050e21c47ea840f005a0ae407c8bfd043235cc06a8f64850f0ae426f84a7081e138209fc02d006654f4087c4d11a9d00b608780e7027e103c08784a301ce00b44508b3f1756146c95b84210a5607d43bf8d7514e2317209fc8a1021e00b409f82870f321462143c10f173604fe08780e7175600b459f8289050e35446a583eb08fa0e548a1813f0f321f6c8ce81f4872b043c0738bab005a2cfc25281f5064e)) (q (ReplayFast.packedGroup 6 0x48403c81e3000101a60d68e17002230640e081931026254c26a822b124e13ea033c01526f6019c03a806880cf00549bd806700d301a400040678036078c090401b80f60054008925510da19ec43486730cde10843bf883526f6019c30486510922112c1d8906703260f7c49b806b071204fc450847f0002576403a91e7003606145ea81ad03ea056406882ed097901ae0b681930022372470b80791c021a0c000844300d630640e0848d157e03545ab81fd023214fc7b6803080d7004470b86831c0201ec8f3801b030a13ec0d680a102b20344949848906ee26a2033d25510da00540088bed104e201400a801126f6064c033813f11420004221807502ae479c0188bd506be574473c85bb1e9a2e02033c01503261a9c210925510da01ec085880510d219cc41a937b1b92385c03c80010886055c0188067183201ac32c91df2746053c0ac406b802219fc2f684fb261603acae889910aa62c8a033ce170022479c27d930b0c221c7426a89ab1e9a58840d64015800a005444e88a900d601bc40280c7183a479c5e1812d17da019c1618157006216e4ae8412d802a22a444e80c7183a01bc035800126f6373403d925510da19cc3378421106a1824328844b00360ec416189371fee06b4186837d030a05641b1848905ba07fc33440c788424954436807b00de042c9bd8015115222746e6867b0ce619bc3bf88350382031c304865108960ec449b95d920ce12342d680d502da4aa40fe410b8dbe0f42063c01517da01bc002810b018e1f143e485c50f9e4424835812d0359042e00a889d11522fb40858def0caa49549bd8dcd0ce620d421091df27460564161832b029f050c1b1848b13ce423c12c912a821701bc9bd8015115222746e685bf018e477c9d181590586050c1b1848b0e1e44aa063c805115222745e195d1058501be00a88a9113a01ec92a867b106a05245f6867f0216217c0b5885d07be37bc32c85bf178601bc60e816f25aa01cc0a1406f8b7e18b433f8209041e084c0639331035a26b44da897d00de30dc468850d0f965312085c01500f605245f6806b000222a444e800524aa21b4210937b0e1a0f441fd86c71bde050c03385bf021630740ab91e700622f0c03982cb12460e740a78474821722744548def0b7e3734434810b02e101ae9bd844300d605c60ab80308293495433788350c12113c801410ba66226a407d868103824c841ad8d9d1c0a08ac3d28bc313ba24da035d37b002a01ac92a886d084220d4339807b0aa216e40854121906a479c1048d1d2885042e221803303c607a405f80b105160b1c0ed83790bca582c0c0953280d74dec2218015115222746e6807b24aa21b4434866f084201ac01881e3017e02c414580fd035a307403d877f106a070408589371372123431f8abf17da381430483b0821701ec3d2844b2bb20d6c5f6406ba6f654e200ad37b0522110c0ab829102164dec019925510da21a441a812100d6400c0b5885d071618b44d78f092c16012c0a4837d05f6050c15f8014829306e4019412182164dec00291df23ce4e8c0ac80751b8e384c60b81210f6e122c896406b82922164018829102164dec03d925510da19ec339866f106a10840b886e709260dbc1d88827126e1c0c833816d05821114117801b00ea0da40358dc723de305a117c8590bca022c29c417182922164148817103d251aa0b8c14910b20a44085937b24aa21b44348673106a10841c5838302e24c6420781c708e6188c00b837d045d0e0e1c58213077105c601985e90096076419a818502e205648c5838883b30e0c31d41498522042c9bd844300f649544348835084212441da886502ae0e2c0f1820882174dec221803300f6495443688690cde108441a83d107f61b7c304814302ae042c92f95df071626bc784860b0bd2012c04982bf0291042e92a937b0886108403d886d07a2055c33788350c121b7c1fd86f9006621a40f183b90216056418791e7274617a4025807503b2371c2458c168773103c68e838b80ea0e2c7098e070f6e03aa148d37b0002144409f81031c2504fe22d838880d30e2422d8192800b04fc1548001000a4dec148838908b6064c09f82a900020014148937b0712116c22f80688713378474c42dd8206384c6e695d906c612240688f888207118c37840799b9201b670b84630325001609f829124aa19dc210874b00da040c05f8773251239040188e272c1601e44f9865902b600143d38595260a476c1984291827e4954436842100320a4209fd37b24aa10240008321027d0a463c8847080cf4954210874b26f60a44000937b00ce12b4169c2a71a9a11946b042c39ac222746ad416795261194560413f82ce01b692a815708124dec5c9856b08421d0c41a843308ee4f7405d8659035a09dc19b82c3028604fc6d3806d09f506f60de8f4322e214148ba41bd837a3d042839172837b14040de429f81b23a2414f8e8c857f2f140368cec8577206c655421b85763d7202dc0330452086c0f7805a84ab2f840038c7e80b70afc02d802083b7095483441a1806610fc21b83570c1606840ed42c183d24c3ca36411b823637d2090c7550065028609080a1002101660be85f102ca1a3478f865327b25194a5481b500b2403a147cc1b1132305a0a3c5b905b902761ea81b4804b07a4019809d01ae182c07a811f059a) (q (ReplayFast.packedGroup 6 0x9481681e900ea008400f802903c6035c0038087108208d468e8d1b00660eec1de888f112646ac3cb8af517de00e67b0821b1ebd00ce010801f0832008400f802903c6021c11a8d1b00a200640198059104601541184007804a00a4010805101ae02c40ab80bf03ba078c0f780f5003e0064019800706fe4c4c106844908260234a408d1b29220c9c411831080530094145402180420096221801f0486021a010c01f03ba078c0109313010d00860f481e303ba02c405f828b01ea007c01c8087003e001441a801900660f1425083bb02960b1c01788590c76017c27a806317de039c45081090051007e02d828b003e016c0ab401f803e00cc0c8804b003e016c07a80430142545c052886d028a0b3c01094330726009411880511a360c8c816826c814b016c02180f50096028400f82cd072d02860d9866f0119012e021801f00b6006402580250e4a101c14d811f0951012e02d80f50086007c154803310be03c4025860b261205340f08251146d012e0e28335009608440f3808d038e2e6c251884120dd023600c837924ba1aac35986b91002100405b404b866a00642be820706f2497435586b30d721004b024043803e00cc06b92710caa582c02581e9049d007e02d828b0086007c04680a1060e23e2046c04300b6007c01282a901ea028406b882301e217c4329868d0562411c1738cd12aba098c463404380b6055c04686e724ea007c02d81cd004a006407580d7092a12bc41194db0462482c68d86030c0a0dec052824b01860c5402140a5894632fc05240eb80b6007c01282a901e2035a046c01f00b6073401282a9011a035c257823101860294075824b01e303749bc40eb846a476c0e340a584320292061cf3104de18ba052d04104de3bb2046c05b003e0094257882304620234a108235282d0236049864f28d607844ed404380ea00cc06180a505a2293200fc05b205a007a013c5bd0b76004200fc1dd03de007c3388673004d007e02d82a903c602fc1458019011a007c4368457106a001441388890dbe1f9c0a18135008502360ee81e903de055c00c946d01562074b06831f06720aba00fc05b055207740f780270162055c05f828b01ea008400c93eb14460e542a795f323824a141a28839003e1b7c9e9808d06b2584c002804b079a0cc202dc0eb03d2078c02d40eb81d6078c0f48075044e00ca075c0eb09ba11e406b80eb80661f54204925b044208c2063ceb112ca3b9a045c00501ad01d61528443011601d2050c1650042208a045c4430862022c8ec8357088610fc21e843124aa0912045c0a101160064221843126f6090c97f91ad056620fc41d874f055e1b7c19482308143110c045843126f60d9406b408b888601d61218075082203d406b93370341021e2088021081d021638183aa8107095c856408184a2350c62883ef1abd01f60c9806f858622a4288406988da119c70b405788ce11b4706404181620f4c0c7403f8dc61d24219403d81ba11ec97f89e4807300e40194021804200f494c817d081a477c41c80570cb2006403e93d91e3e149c02082fd2962062a01ec057004201bcaf94021804200fc0f1803d003200cc0f481dd017e02c40ab948d005e020c2f4804b047d00f60f18021205a0aa401f8057007a215c00c81e903ba02fc058815700d100860f484430396015c04086e318b6008434785710ade1fe4aeb4081888600fc13b851d00eb10c49bd406b842e02d4056812b013900fe01f830f0cb200640f48217039606d4a46817b07c5000e00182571ead00fe00c830f010202140e981e9291a0f8a01ec1050cb200fc02b92db0dbe20d44f49585036e00f409a403f836e015c32c803f033a20d41da86df2b0a09ec12f80871e8d00fe0198229007e066402b8835076a1b7cac2825e80af07a403a803300d603d4045821700ad022e0198659003209dc1888423066d01d6035806f885e4dea035c22b088601ac1bc8ac9100208ec0a986ab0d661ae441982b90cb2047c446863b0e6213b4135406b83c60b1a02ac3230621006e41a82bc802b044c2534005a4aa4dec33d886d000a005400d844300320e9c02a80912746055c145902d03c607a405f80b100d34244a468083005d015692a886d002a006c00c83a726f6110c41a80050ce640b414580bf02ae424432a808b002a006c00c849524aa21b41d3937b0886055c8168005051642440b586e70caa115c41a8ed908421fbc05f80b103c603f4911859d03d21d2c111866f0c121e5c33d8537258e010c951814b06f20ef408a825505d20f0418488a11dfa03cc5c58c7718ea03c4949401b8032108400a9255000a006c03384950dce20d476c937b05261f642b287db0cf619cc33780bf016201a4ad484570caa01540998ac7020101a600a8421106a3b649bd800500360a4c3ed9255092a019c3738189005a19bc30487d90aca00043398299026a06f4256810d08c621fc6e38dc100463712033d2550cde20d424a860908423b649bd82930fb2269437481572311006e000801526f60c8200ac01500224dec03d801b02922fb40338dc91c2e01a411593a302b2064c1b191e7102644bc2458c1880d30054034806700f6006c9bd801102922fb40358079000101ae27d8e171b92004401988130c220b9426a92271e9a0cba034c0150022006c03d814917da019c9bd8dc900d2) (ReplayFast.packedGroup 6 0x4240758217035a1794b21806d113a371c60b8dff03820292036c08b08f6384caec8b73183901a606b807b004a053403e81031c26576406d8def08ae0694009406381ae496c33b82ab002e1964720808b00f60094031815d02c60b4c03484a7098a2fa2034c16302ba02c407494c30759018e92d867b0cee19bc155810901d6129c10b94af014e0c0402d402b802e0054045847b0062035c03d802500fa0b4c081812b27b20594a198e131b9a30740d6815b05761a040e0802b06f24f6c0ac84a702ea112c97d925b1c0a19dc33d94af02be02fc074401781ae196441a807b10e238e40e580170be2263434681650e9a0e3c3d091f0802f00c400b815b035a090c0ac80550116127412080631c264f9460e406380aa005400b81ad01ae20d471c877f04860564045849d08f622740438c16802f035c03d8217002e10d200ac0d7106a00c4045801500d222240368dc90486127402a8d99183205d4031406d80da0092034c02501ae20d4034401581ae20d4012801500d338e403c4015804a00c40458889002a056c0348078802b1e940458889004a385c43f887d0022035c41a803100f6025c32c8e4102720054034859d0b6637ac2768acf01121ca4a0f83a50a660ec474f8ff9216a49d43fd807d13c23f3200ac0d70cb2022c03d8014812f009404b8139848601e204bc4fb0f4a022c44480251c2e21fc008803101ae366404b80690b6637ac32a941f18f60e9472083ed01db103c84d409780f20092034c0251c2e21fc01880110d02022c23d849d183201a427d9293135226ac07d8959253a19942ad406981ae496c121808b093a01a432c8e410f4a009470b887f283e0e947fc4087819a1514473923f2456050a034c2431b321e9468c87a11832004406b807b00d206b410c93e5039619647048165071d01a601280d700f6090c6cc87a11c2e21fc43e88350396085c10185f10ca21a3496b8e410756460a031ce01012e4d3a020c2f1073a3372009c0d701fa215c42c806317da01a401280d701da207409c85f1106a0064346801308ce04fc0ab88711c72072c04340138032004c34680d7103a03b42f8802503020b4c058804100c20ec40a095d880c320d403084b48283385c34681f90be2035c41a808b08f6112c49b8189038a02140a041898c9230740b795aa8303385c0fc864901ae20d4045847b0ac238e41218055183a0ec4aab95ab2bb104e62f88835003211b4234889d00f2072c346815710e238e4043c339076247c2034c06317da009403488a9002d01a600c806902ae054a031c0d701fa216442b8805106a022c01285f91446018c206812102b2050c24d8e3900aa005c11b84eb06561e9c23380c5114222a47f4815706ba00c456782f11c65018e07e867f100a0f7c0fc85f9011611ec01280bd02b2126468e813f00f2040c057401781ae10340ac81430242015411b88351c721dfc07e88590116126c438807d100a11ec1ef81cb01ee288c120832b0f4e04e403180b92b864b0c91b935f0c76005c962808700020a2a031c0d7081a05640a18055046e022c23d827505c6018c191828b035904e6012891112261c7449c926507660e1c9b086011102384a090c0d7081a056403e80fd004a57cc09f807905a6040c6e6836301ae03f442c8857011640cc3d987cb206e40544448139031503f606b83df0302103403e8159028606240c780310d1e048407e418981ae06040a1840d02b201f40c480250116126c02a9441046e0e6c7fe418f80fa022c23d8025027e01e4a1981030482384c6e686850c7e16e41b18697135203ec49a93210766307411b8c29126d062e06b840d02b2022c557814300f624dc253905b046e0c94089815726fe097472080708313035c41a885d0cb20606045807d01fa0eec207417f848205fc44e89bd177905fe15a8e1280cf39a426c8c34800f001c0334041800e0102009c007002505f6003836c82f7001c0e44171800e08120b5c007056d0586003829282a7001c0bf414f800e0e320a5c00704d1052600381ec818b001c0624145800e099a09ac007072104ce0038370825b001c27c412b800e0d9a090c00705b500de0038036823f001c6534119800e114208ac0070cd5043600394508217001c1624109800e51ea080c007232903f6003935c81ef001c4dd40f5800e43da079c007209103c60038fa881d7001c0f840e5800e414a069c0072031030e003903a8173001c22a40b797323d92052c5b11c35018627b863b00c21c2a050c007082209c2047c00704e1023600381610fd61f9c1fe85e0810f13d404789b2809f013c16a405380a658ec07b4049800e100a01fc0490dc61d2401f935b017215ac2b180870d661e547dc8820810f001c0ef809f097e0a7a03ac7d32a321782031ca5f0492346418c8c7a8003001c000805f844208f2024c1df0095002e0038001001621c4024400b8016035c41a888d01160c0c1a7400b800e0004005804980920b4a005c0070016035c41a888d0002022c02a849902b2333c0a189d9063208dc14e90868017035c41a888d0272002c11c4049800e000422e83888017022c005804900b7001c636400b800e222418182f70f3e1e9400580bb045a039202ac0d301ad012e0038d7a80872fbc073889b052900ce7b88e30805326f46c74025800e0002010c0070eed007e2d3827c800f)))) (q (q (ReplayFast.packedGroup 6 0xd40cd81a70056196400c82170096006c02e91852b861acc005872b10a6006420f8155080a0d2409d405d8846002a00dc04b003600aa025c021006a069c01586590062215c9af804b00ba002cabf84ea80bb3c040b5404b80420594015803510ae21440d38659006257143fc804b12ce002a025c5f50d66279c77f4035820a00ae018802b04420a2a015cd431a9200b45744021842e02ec14580350096087401580208097017405d8b77051602d49ec83a1132a012a02ecdb900ab0ea46cb404b84e6085c4538dbd1b62368423584cb01e500d610b80ad051602d405d80310cb2006421a93d900d60e844ca8035075e04a42fb8187009636446d288a11b51012e0258db91b2e36bc6cf846b065a132c07a404b809636541aa832d01a5012e0258d8f1142368a025c5b30996464a01ac0190cb20272019cbad048e489a018cc6516363182015c6af0329009e0ab8e4680472114013846908b6229401140278aa211a422d802707ee00ac718803317a6229425c90bf02de24240668d3a805711a445380279cd22f5c71a868107ea2452011c5512a5a397c7348e3100fe05f485f8381166e34ec6dc8991019a03ecb1240178aa207cc28482191c6a54b40208e62802703fc72984b9217e033c07c8f82802311a422d8dd902a20a5a005c0d7002620d4005802500fa119c153846d05c2109c71c8e13183a004426c8239069e012a00ac0af1785004e0ab800a802302ec005c02501ae00c40368e410016009c0d6807d0022004c00a8017028e16e43e285d51c262ef40a1810307f2090c37b84eb01d9004e03e802508ce0a2a008c07d0062002c01381ad00da035c41a808b00f60094009813f10e2090c2138e391cfe075c0118861024e0042011c1cb104e5614346808505ae01e41e780b88027002c01880150416168a008c0d7106a03f4430400b8026009403e84670516002c012801300fa04fc121815900aa035c213806d035a050c275835d251d002e012801300fa04fc121815900aa035c2138011018a01b410b800b028613ac011400b8022085c0058025002601f409f824302b2035c41a8e3900aa109c0a780c500da161c0a184eb06ba08dc74d89e120f9002e012801300fa04fc06b88351c72109c438801100da01ec73f81d70056577c42e80fd0016085c2f2402b904e561412981528023004c045802500221274043402386ba04da008c01301ae01b441a80310046004444f8c3100ba21c402a80350cbe1a145248fd70056394a02ec06f002500d6018806d0026008c008889f186201c402a803511ca239c8e58987294a394c0158fd70c8601f201ac24302b20154018806d01ae004c0118011113e30c4038814f106a2664729807d00563f5c05e8805288500ae06b88351c721e840e5807b0d1a18241d580350761008e06b8835011611ec03d8681114222a40fc832f252605bc4d480fb03ee50f40df83890486015471c815903f601a4aec4013811611ec01880170056384c5e186810112373400982331839004e03e802b0062384c34080171786035c036808b00f6128c0e281590026008c1a980628047022c2518082802701f401580891b9a022c251815906c6005c02e8e13002a035c0368e4124b619dc4368379012a004c0118123042638ba04ad1170f5a4462044c0310056384c34080171786005403680d7106a022c23d807b0486127402a8e39039605640c48e0500d31e8403e8063a52626b48e5864904fa33245f6814d071d00ae00b802b025e0054031802480570054012806300da035c938883510ca1b7c00b8015113a2ef4012887f1c82090c213815900fa56141f281a30dee426a005c00b01ae01b472080230056005c097801701162224018802501060894a4d893700fa040c709868100d1020e00b840e8057009404380d710ae03f40458889048600ac093825c8017035c42b8025002200540058bed286601f42078243027d01be04380248017035c42b801500da3904005808b00462224478803101061b84037408381ae004499889ad186e18fc005870d01162abc0a180890696132c041850e8113215c44488f10e5201be444883505160a2412e805a8047035c036807b24b602241fd885705064ebc01180d700da3904018809500de22a444f80a31fad02568bc87ad22f5008e06b806d1c8200c40128011002a0d2c5f6802309963374258917a8113035c41a8e3900da39040128089010e0052044c0890f7e1eb48bf4089a3021ecc8be4087827e01f203cc74f060602a48e1868d065501be65d889d196d01b6018806f0486056403e80d70ca2195432c863d004a01b47eb846900e2054466488dd0e3a060c71888a9069501c65ea8bd280df01f406b86510caa009409f807902060a6412080411c2501b606b86510caa196431e817f002901a60fc889d1b9a277460e402b8486056406b88351c7201540458143199e0c9411b8070802f005401280170056018e081806e8057005c04580630056090406b8659002a00c403d8e131b9a16e40348c1d09461294089809504222fa40bc815903ea04841b1937f037649c419d811d21c501a66e681c11c261dfc34280d70cb220d4045847b26624d4c9ed89a902da05d44c0815925ba08ac8ef8e05100a1b7c17894bf1bdd018e06b925b0cf619bc0158241002e19647208015011611ec018806300d2) (q (ReplayFast.packedGroup 6 0x23201bc27704fd00d61458025006e00ce190800a806305ec879402f800a0142015c003104500a619f8166803f21fc4099070803b0074072839f01e100761cd83991f6d005681f9143014e3e32003c015000e00146f688991bdd005600388a71142002c0018e34800f00140778de8800b002c001c0030032001c0148005081e007400880150842496c3f387ed10da0f1c0ab847109de13cc14585e0802b001c41a8029000a103c1219517000605849ee8029000a103ca8b8007106a006400e885d0f1a00443cb8791005a085414d80250516086400a40118486004200ec8570e4a049422740058052000c003883500320014223885d08461e5c39287d1003e113a002c0910052000c00c8007106a215c0028e7724b6102c3f387ed2be619bc33d886d27ba57140308f1f01ee0594ae780e3033e0112002c02910ae000c00380190f3200140ae8163003a016c04f834f02ae0bfc1459090803b20d442b84b30f2e1e449ee803f0fa6011c1b78f9d187249d4ad4841d003a4e7406c40058f320244a0f87970f1a1e4401488570006001c41a802d00564f7410a8025005e001411e828a805f1e443c68007106a000c014885700564f7410a801906de011c3cb8799012200bc13183b70c762fa404d8f0c805f072c9ad80b880571e5c3cc802d00321fbc0b0805b25fe072c035809f069e055c220948d0bc202fc0b892a3205600ba014c0030032001c41a802d25b621841d38405080e1f442fa86b90ff21fec08887990216058402d81cb03d60d3c0ab91f0803f0ab4220805a800b3bfc19482a30361000e0018243000a00461908024800b000c00388350032107c432840d01ba00b43d485650022086408a8025000a00341e283bb0c76005429781110f2e162404987e1070a3c047b190351fd6013c81b401581f208041c28f62802320d4432840d10ba03740c284a3044a2e6c295829b038e19cc0ec87db0dce014c29a4003804a006400380dd0022007c016805f0006055c00a401f906a3f5408887970ce621c421084a7205e409c5f440158062159406e8015188600ec63a8c7918fe31dc23180d1067a319c2a2953d17b10056234845b191a32746268c9318e207eca9e8be0800700b400c800701ba20d420f885d10ca0044275805f0aca000c234803b002a08440d5803d05ea129c4388e3902ae3f543ed82ef023616ec1304003805a006400380dd106a107c42e8865002213ac02f85650006005600a8385073209649e5935f1f61000e06e87a9042206ac0d2803d05ea029c2538e3905f20e640014015870a0e647f5935f1f3d004600388350032107c4b94007800e00b4014801f0022001c32a86590ca200b400a877f00d2391c7188bd31cbe1e0472940158022001c0168e770029007e0088007005a3f544388015804a11a4a9f4011800e19543288629005a00447ea8c3f10e20052008c0112a7a001c32a8651005a005400380290059004600386550ca200b40088871003e00a6012846702ad007e0168015804a11a422d801f1bb100460038651005a572c0088015176200942348d35185607ec726401580221944016802500ae055a008d2552b96001c32a86590ca218f4314802d002a009423484671eda086407c80e7029e00440978f64802b496c3bf95cb000e195432c863d005a00541218025003f0a64234845b0082374200ac02508d2005400f8e231a4638a40fd8c1e803f19fc0208bc9003e38f200acdad1b5224846d140078caa1964328863d106a00b400382432a7a21c42138fd50056009415080151bce37bc0148bb8802b005443880331bfa34547548c14806701040198157177500ce40989bd2ba2169c6c940159786384c00a8e0c8057001c4388fd50486195432c86510c7a00b4012805708da2f0c6f78e13002b38146ce867f003d001e00382d30049001e0ab828b0056006420286550ca218a40038a2310b200d400a87db0842496c0ab8033062500d604c87d30499001e00c84050caa18a441a885f000e005404c8f9d29da1f4c0e1849506de030433b806500e9005632a81572121001e00c840510be0f7c32a86590ca220d401687e1000e0af4146809308f6128c0a580148067196421092ad005a216408f402b8516194401686290c7a196432a80050022006408880cb0056545c2518bef01f208647b5402b8caa00b4314863d0cb2001400880190222032c2078247051a0d1a008c47b004a0a64234845b052e00446ec8ddf0cfe33746e88c3f1eda37545a58b730b5e303c13e84a31b1900866e284631c19006e010801b18120dac602401b803600ac5d68063175d00ae0b7804b005636e46cb8daf2bca351a015c07d0036012c0198035004222846d983410c86009401591cb08ce3db46d189ad258236a2019cd9d1b2a350c4098032809700d4010805d150a30146cb85090096366a031c8a117650176010803500c6351c02e806988d20092031c021006a228402ec0191b720d04025c651001602ac1d392da806b00d40478d42806b006c018804b006a2ecc6dc80731b46229c0158dbc806b00d402e404b8062006c0258a8f176636e41ff8eed114e002c0628dbd202e037420f830a8097006c025805d91422eba025c031006b0ffc061846b0515008600c802080574ba40054021842600c405a80ad00ee0b2406f941d022e096a00dc07d0042) (ReplayFast.packedGroup 6 0xa1c415893a800f003c00c8007112a2e6c31181c6800f006c00688a7000a003c005800901ba006400f8001005e226470285af0046010468d80d1062e36740e781730042005c01380070bb2005424480131b99009e8fe88cd2989008600688a7000a003c005800901ba006400f8001005e226470285af00460084020401b801a229c002800f0016002406e8019003e000401788991c0a16bc0118d1d039e40fc3ed801a8047229c108812b17d21ed40cb814d2b364c5a00fc00d1132229c00c800b0f2e2e6c6ce8009000a007c10880410046005c99e80a70261008e0058009000200bc006800500432b2c118401f80161e5c00dc0191dce002c007811f005900660068647114e2264002800b0012037468d8001005e003c1a8801d019a00643cb801f002e26e4492927d1b990066000802f01ba03e470280b70b5e1f8c7b540098036002400593370031006e004800b0f324cdc012901d094a3bd4931872f109620ec43784ab0066006c0054009800600840028d1b001e08c4011808100120a2c0178323202d0026002800300120074010800d02ae005c01182311a3614246cd848f051600bc066832319b1008e00480030486003c0028025001600b401c811e8013000c0028d1b0016008c013802900121aac35986c10d7221b441d8b95080222340079309038a0014005802d002200ac6e68e191b3a38140998b0106c60f9c5ff802e8013003c01493090016008401380050006346c1188009005e0c8c01680810062536c9d2812c8053002c00781c5004e00a4251802d24ba57cc0a44029843e125435386ab2746041c8ed8894804f3b9c75881192602135c3cb960527c1008e0ab8021804a00840248032804300940148003000a346c006800b004202ec00b802305b200cc00e80d5001a0014121803502d2366a011c027004500860128029004200da014c145005100de001801d001a00bc0028d1b063a033401280f91ec214241b080c91c06090c00b833d0a8a366a010c003003a003401780051a360c74066800b0f2e0f5c003864502ee005c00fc5470b9e02ccaf0401b82ae00ea006c005001a000c0088e12801b0014006831b003e0124005887103a2043424e84950132090c063801b000a08c4007802510fe0154855909b095a0fbc708401b800a08c400593371a36090c11b8055021d0036002823100164cdc68d8243003e0154247800d005e03342a2801b11ce20ac91f82f31c71006e2a288e512725504928814f1c21003600f8243001e0014012800b0002006c0108037001a009a01bc03d1bfd0086002800b266e346c06a82310486003c11b899911ca24e4aa08e11018a053c7be941d20f9007e0018e12801f001400782430821003e00780050822075420c401d800a0a3c60e400f8016003c00cd517000a002c01680030022386460e8d9d12623732008c003001600b401284631b8e22646e5400f800a10440028011007e055c0588017001e00dc0218011005e0014012800b003200b4001841900b24644010802b003e0074709814d2995010e0028025001600b40018038801f06340028d1b00220094005802d0006003c01cc34308c60d42007c039001e19bc339867b066603aa01cc2eb0f2e03e402180388083001416f403f80660092008c00b007e0044145403d9136394201ac00509ae002c012800d004e0b6499b8d1b1132191c6ce8c1d017620b40ba848f01aa005c01a800709862f0c19e95a0806b13a4475402780020a143cb93ad0bae0f5c09e804d0fd5008e0008797275a27b42eb87eb0dba0d3200bc54b002e391c44d8e44802f229c811401383ca4cdc4388ee70b1e12742e8400d828a00a41454009842600d2000c565000200b2001c00b000600f40058025005a119c0068565005e0374004846902fa053c1188d1b0026104401188a71b7a08dc00b837f00ce24ec1828e4a8047346c0be814f1cd236e4087882d002e24ec1bf4017818e127484a400d807a03140be814f001a43ac0048025001600b423484670032000c99b849d1a360dfc00b802307ae394c06a8f7d05162c92011c025001600b423480030032002401e93371a3603140be814f001a43ac24e837f002e39a42338027000e11a42338023005e085c1428bd306e6394a00bc46908ce229c26c8e4b03f639641eb8285002d00f6012800b005a116c2348ddf114e000c6f14013804a002c016845b08d2000c009400d804a002c016845b08d2000c006801384860e046f1400d8016000c0048025005a119c00c8417035e069410b8211005e00342f89433297a0ac425794db0ff210040ab822c801b002c0018009004a00b423380191046055c1bf802508b611a4005800d114e17ac1a08e4b124a378c99b8d40801b116c23487a91cd2391c72f807f00460f5c00940098016000c01e8025001600b422d846908ce05f40a780c50082159401b8279001a002482b83bb070a40d2006c243023d002606e83a3005a1ea420c804500964be40d48009008e1f6400683c307760e1436a8eeb1fd6099481b400d9de23a3c82c800d0daa09947f8404b82020eec1cc8faa808f41541c283bb2065011680383bb070a4002004c6c9074646844e489cd243a47ec8f082810012011436c8ee507863bc2022c2590a75010680b901b07760e1480a403f800a104201ec00b005a000c050403b8132))) (q (ReplayFast.packedGroup 2 0x4017800d000a001c00188a10026380c2d7802510fe003c00a82431dce0dd43ea87db16a6451a00ac0050022000a009c00b0f2e000c00280131dce0042009c00d00160024000802f000a08c400188a1000e037468d801d002a020400940158006001412180108027004c6cd4003800e00140018e188027) (q (ReplayFast.packedGroup 1 0x740058009000200bc00280070026380c2d780dd1a3603441218d9b091e15149f28abf067a1ed43bf80170be21a3471c815701c204d2007c00b0012) (ReplayFast.packedGroup 0 0x280030022003400188a1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38780 : (runProg 6 (evenMask 217) (s38780,get4 s38780 0) p38780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h18 h64 h70 h78 h84 h90 h96 h112 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u82 := (R u18 Z883 18)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u17 := (R u49 (R u18 (R u1 Z840 1) 18) 49)
  have good : Claims4 f s38780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2937 113),(R Z7321 u16 16),(R u1 Z3 1)⟩,⟨Z758,Z3996,Z758,Z758⟩,⟨Z1431,(R (R Z5245 u90 90) u126 126),Z1431,Z1431⟩,⟨Z2178,(R Z5770 u96 96),Z2178,Z2178⟩⟩,⟨⟨Z172,(R u64 Z3174 64),Z7504,Z172⟩,⟨(R Z1067 u17 17),(R (R Z4462 u90 90) u126 126),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1575,(R Z5382 u84 84),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6190,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z359,Z3505,Z7658,Z359⟩,⟨Z1188,(R Z4724 u126 126),Z1188,Z1188⟩,⟨Z1850,Z5521,Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z6795,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3680,Z7837,(R u107 Z554 107)⟩,⟨(R u18 Z1309 18),(R Z4899 u126 126),(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨Z2022,(R (R Z5644 u90 90) u112 112),Z2022,Z2022⟩,⟨Z2797,Z7110,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2994 u90 90) u126 126),(R Z7338 u16 16),(R u65 Z26 65)⟩,⟨(R u18 Z894 18),Z4200,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1471,(R Z5293 u112 112),Z1471,Z1471⟩,⟨(R u43 Z2223 43),Z5793,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R u64 Z3280 64),Z7533,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u18 Z1108 18),(R Z4546 u126 126),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u127 Z1616 127),(R (R Z5413 u84 84) u126 126),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z387,Z3553,Z7699,Z387⟩,⟨Z1206,(R (R Z4797 u84 84) u126 126),Z1206,Z1206⟩,⟨Z1876,Z5556,Z1876,Z1876⟩,⟨Z2660,Z6825,Z2660,Z2660⟩⟩,⟨⟨Z599,Z3721,Z599,Z599⟩,⟨Z1330,(R Z4977 u126 126),Z1330,Z1330⟩,⟨Z2051,Z5677,Z2051,Z2051⟩,⟨(R u127 Z2830 127),(R Z7175 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u107 Z3044 107) 127),(R Z7357 u16 16),(R u65 Z65 65)⟩,⟨(R Z960 u17 17),(R (R Z4296 u84 84) u112 112),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1503,(R (R Z5327 u84 84) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2244 43),(R Z5826 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3357,Z7573,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1152,(R (R Z4582 u96 96) u126 126),Z1152,Z1152⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5452 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2519 113),Z6494,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z429,Z3585,Z7739,Z429⟩,⟨Z1222,(R Z4839 u96 96),Z1222,Z1222⟩,⟨(R u45 Z1904 45),(R Z5584 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2700 49),Z6856,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u45 Z634 45),Z3794,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1390,(R Z5018 u96 96),Z1390,Z1390⟩,⟨Z2067,(R Z5709 u96 96),Z2067,Z2067⟩,⟨Z2852,Z7229,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3101 u128 128),(R Z7379 u16 16),(R u65 Z128 65)⟩,⟨Z997,(R Z4402 u112 112),Z997,Z997⟩,⟨Z1524,(R (R Z5358 u84 84) u112 112),Z1524,Z1524⟩,⟨(R u45 Z2308 45),(R Z5858 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z335,Z3460,Z7634,Z335⟩,⟨Z1168,(R Z4666 u126 126),Z1168,Z1168⟩,⟨Z1780,(R Z5483 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6758,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3618,Z7783,(R u78 Z492 78)⟩,⟨Z1254,(R Z4871 u112 112),Z1254,Z1254⟩,⟨(R u70 Z1976 70),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2755,(R Z7056 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z709 78),Z3842,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1414,(R (R Z5206 u84 84) u126 126),Z1414,Z1414⟩,⟨(R Z2097 u112 112),(R Z5748 u126 126),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2882,Z7261,Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2956,(R Z7325 u16 16),(R u1 Z8 1)⟩,⟨(R Z773 u111 111),(R Z4030 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1437,(R Z5256 u126 126),Z1437,Z1437⟩,⟨Z2202,(R Z5775 u96 96),Z2202,Z2202⟩⟩,⟨⟨Z185,(R u127 Z3252 127),Z7510,Z185⟩,⟨Z1090,(R Z4494 u112 112),Z1090,Z1090⟩,⟨Z1583,(R (R Z5392 u84 84) u112 112),Z1583,Z1583⟩,⟨(R u45 Z2337 45),(R Z6246 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3521,Z7678,(R (R Z375 u6 6) u16 16)⟩,⟨Z1192,(R Z4768 u84 84),Z1192,Z1192⟩,⟨Z1858,(R Z5532 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6800,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z3686,Z559,Z559⟩,⟨Z1314,(R Z4940 u84 84),Z1314,Z1314⟩,⟨Z2029,(R Z5653 u96 96),Z2029,Z2029⟩,⟨(R Z2811 u63 63),Z7120,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2998 u90 90) u126 126),(R Z7343 u16 16),(R u65 Z30 65)⟩,⟨(R u18 Z901 18),Z4220,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1489,Z5300,Z1489,Z1489⟩,⟨(R u107 Z2228 107),(R Z5800 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u64 Z3284 64),Z7541,(R u65 Z237 65)⟩,⟨(R u70 Z1129 70),(R Z4558 u96 96),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1626,(R Z5421 u96 96),Z1626,Z1626⟩,⟨(R u113 Z2507 113),Z6418,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3560,Z7706,(R u70 Z391 70)⟩,⟨Z1210,(R Z4811 u126 126),Z1210,Z1210⟩,⟨Z1880,(R Z5567 u112 112),Z1880,Z1880⟩,⟨Z2668,Z6834,Z2668,Z2668⟩⟩,⟨⟨Z607,Z3758,Z607,Z607⟩,⟨Z1365,(R Z4988 u90 90),Z1365,Z1365⟩,⟨Z2055,(R Z5685 u126 126),Z2055,Z2055⟩,⟨Z2840,(R Z7179 u16 16),Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3065 64),(R Z7363 u16 16),Z88⟩,⟨(R Z983 u84 84),(R Z4332 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1507,(R Z5336 u84 84),Z1507,Z1507⟩,⟨(R u43 Z2249 43),(R Z5833 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z302,Z3388,Z7584,Z302⟩,⟨Z1156,Z4596,Z1156,Z1156⟩,⟨Z1731,(R Z5462 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z6562,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3595,Z7757,(R u65 Z449 65)⟩,⟨Z1226,(R Z4854 u112 112),Z1226,Z1226⟩,⟨(R u109 Z1924 109),(R Z5595 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z6869,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3810,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,(R Z5034 u126 126),Z1394,Z1394⟩,⟨Z2074,(R Z5713 u96 96),Z2074,Z2074⟩,⟨(R u64 Z2857 64),Z7239,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨Z146,Z3105,(R Z7386 u16 16),Z146⟩,⟨(R u18 Z1002 18),(R Z4416 u126 126),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1532,(R Z5364 u84 84),Z1532,Z1532⟩,⟨(R u45 Z2312 45),(R (R Z5866 u112 112) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z342,Z3465,Z7643,Z342⟩,⟨Z1176,(R Z4686 u126 126),Z1176,Z1176⟩,⟨(R u43 Z1789 43),(R Z5494 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2574 u82 82),(R Z6767 u16 16),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨(R u78 Z503 78),Z3633,Z7788,(R u78 Z503 78)⟩,⟨(R Z1278 u17 17),(R Z4878 u112 112),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u70 Z1984 70),(R Z5626 u90 90),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2763,(R Z7060 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3849,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1418,(R Z5220 u126 126),Z1418,Z1418⟩,⟨(R Z2101 u112 112),(R (R Z5756 u96 96) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2889,(R Z7308 u16 16),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2964,(R Z7329 u16 16),(R (R u1 Z18 1) u17 17)⟩,⟨(R u78 Z804 78),(R Z4044 u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),(R Z5269 u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨Z2206,(R (R Z5780 u96 96) u112 112),Z2206,Z2206⟩⟩,⟨⟨(R Z191 u84 84),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7517,(R Z191 u84 84)⟩,⟨Z1095,(R Z4508 u126 126),Z1095,Z1095⟩,⟨(R Z1594 u63 63),(R Z5399 u84 84),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3538,Z7685,(R (R Z379 u6 6) u16 16)⟩,⟨Z1197,(R Z4782 u126 126),Z1197,Z1197⟩,⟨Z1864,(R Z5543 u96 96),Z1864,Z1864⟩,⟨Z2648,Z6809,Z2648,Z2648⟩⟩,⟨⟨(R Z587 u16 16),Z3707,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u18 Z1318 18),(R (R Z4950 u84 84) u126 126),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨Z2041,(R Z5664 u96 96),Z2041,Z2041⟩,⟨(R u127 Z2818 127),Z7138,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨Z35,(R u43 Z3019 43),(R Z7347 u16 16),Z35⟩,⟨(R u18 (R Z907 u17 17) 18),(R Z4246 u126 126),(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨Z1494,(R (R Z5305 u112 112) u126 126),Z1494,Z1494⟩,⟨(R u107 Z2233 107),(R (R Z5809 u112 112) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3322,Z7558,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1136,(R Z4566 u96 96),Z1136,Z1136⟩,⟨(R u64 Z1632 64),(R Z5432 u90 90),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3569,Z7719,(R u70 Z395 70)⟩,⟨Z1214,Z4823,Z1214,Z1214⟩,⟨Z1884,(R Z5572 u112 112),Z1884,Z1884⟩,⟨(R Z2677 u84 84),Z6843,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z611,Z3762,Z611,Z611⟩,⟨Z1378,Z4999,Z1378,Z1378⟩,⟨Z2059,Z5695,Z2059,Z2059⟩,⟨Z2844,(R Z7183 u16 16),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3082,(R Z7367 u16 16),(R u1 Z104 1)⟩,⟨Z988,(R Z4364 u126 126),Z988,Z988⟩,⟨Z1515,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1515,Z1515⟩,⟨(R u107 Z2271 107),(R Z5844 u112 112),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z310,Z3399,Z7598,Z310⟩,⟨Z1160,(R Z4614 u126 126),Z1160,Z1160⟩,⟨Z1756,(R Z5467 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6587,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z475,Z3606,Z7772,Z475⟩,⟨Z1237,(R Z4861 u96 96),Z1237,Z1237⟩,⟨Z1943,(R (R Z5606 u90 90) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z6875,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3817,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1400,(R Z5047 u112 112),Z1400,Z1400⟩,⟨Z2079,(R Z5730 u126 126),Z2079,Z2079⟩,⟨Z2867,Z7248,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z160,(R u127 (R u109 Z3147 109) 127),(R Z7393 u16 16),Z160⟩,⟨Z1008,(R Z4434 u90 90),Z1008,Z1008⟩,⟨Z1541,(R (R Z5371 u84 84) u126 126),Z1541,Z1541⟩,⟨(R u109 Z2322 109),Z5994,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z346,Z3491,Z7648,Z346⟩,⟨Z1180,(R Z4696 u112 112),Z1180,Z1180⟩,⟨(R u107 Z1819 107),(R (R Z5501 u112 112) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R Z6771 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3641,Z7797,(R u43 Z521 43)⟩,⟨Z1293,Z4886,Z1293,Z1293⟩,⟨(R u70 Z1989 70),(R Z5632 u90 90),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2776,(R Z7066 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z720 78),Z3868,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1423,(R Z5230 u112 112),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5761 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z7312 u16 16),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2971,(R Z7334 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4102 u112 112),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),(R Z5273 u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨(R u43 Z2214 43),(R (R Z5786 u96 96) u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z206 1),(R u64 Z3276 64),Z7526,(R u1 Z206 1)⟩,⟨(R u18 Z1100 18),Z4524,(R u18 Z1100 18),(R u18 Z1100 18)⟩,⟨(R u127 Z1611 127),(R (R Z5408 u84 84) u112 112),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3545,Z7694,(R u70 Z383 70)⟩,⟨Z1202,(R Z4791 u84 84),Z1202,Z1202⟩,⟨Z1870,(R Z5547 u96 96),Z1870,Z1870⟩,⟨Z2652,Z6820,Z2652,Z2652⟩⟩,⟨⟨Z593,Z3715,Z593,Z593⟩,⟨(R u18 Z1324 18),(R Z4961 u112 112),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R Z2047 u111 111),(R Z5668 u96 96),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2822 127),Z7142,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u107 Z3035 107),(R Z7351 u16 16),(R u1 Z44 1)⟩,⟨Z953,(R (R Z4274 u84 84) u96 96),Z953,Z953⟩,⟨Z1498,(R Z5316 u84 84),Z1498,Z1498⟩,⟨(R u107 Z2240 107),Z5819,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3328,Z7568,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1148,(R Z4574 u96 96),Z1148,Z1148⟩,⟨(R u64 Z1640 64),Z5443,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2515 113),Z6457,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z399,Z3575,Z7735,Z399⟩,⟨Z1218,(R Z4831 u90 90),Z1218,Z1218⟩,⟨Z1888,(R Z5578 u112 112),Z1888,Z1888⟩,⟨Z2681,Z6851,Z2681,Z2681⟩⟩,⟨⟨Z615,Z3767,Z615,Z615⟩,⟨Z1385,(R Z5012 u96 96),Z1385,Z1385⟩,⟨Z2063,(R (R Z5700 u112 112) u126 126),Z2063,Z2063⟩,⟨(R u64 Z2848 64),Z7205,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3094,(R Z7374 u16 16),(R u65 Z118 65)⟩,⟨(R u18 Z993 18),(R Z4384 u96 96),(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1519,(R (R (R Z5347 u84 84) u90 90) u112 112),Z1519,Z1519⟩,⟨(R u107 Z2278 107),(R Z5850 u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z328,Z3418,Z7602,Z328⟩,⟨Z1164,(R Z4632 u112 112),Z1164,Z1164⟩,⟨Z1774,(R (R Z5471 u96 96) u126 126),Z1774,Z1774⟩,⟨(R u49 (R u18 Z2531 18) 49),Z6742,(R u49 (R u18 Z2531 18) 49),(R u49 (R u18 Z2531 18) 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3613,Z7777,(R Z484 u14 14)⟩,⟨(R Z1250 u84 84),(R Z4865 u96 96),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z1965 u6 6),(R (R Z5611 u90 90) u96 96),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2748,Z7043,Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3823,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1410,(R (R Z5198 u84 84) u96 96),Z1410,Z1410⟩,⟨Z2087,(R Z5741 u126 126),Z2087,Z2087⟩,⟨Z2873,Z7257,Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z164,(R u64 Z3162 64),Z7499,Z164⟩,⟨Z1057,(R (R Z4450 u90 90) u112 112),Z1057,Z1057⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z5377 u84 84) u96 96) u112 112),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z350,Z3498,Z7654,Z350⟩,⟨Z1184,(R (R Z4704 u112 112) u126 126),Z1184,Z1184⟩,⟨Z1833,(R (R Z5511 u90 90) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z6775 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3670,Z7819,(R u107 Z545 107)⟩,⟨(R Z1302 u90 90),(R Z4894 u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2017,(R Z5639 u90 90),Z2017,Z2017⟩,⟨(R Z2784 u126 126),Z7091,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z3879,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1427,(R (R Z5237 u90 90) u96 96),Z1427,Z1427⟩,⟨Z2155,(R Z5765 u96 96),Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R Z7316 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2942,(R Z7322 u16 16),(R u1 Z4 1)⟩,⟨Z764,(R Z4010 u96 96),Z764,Z764⟩,⟨Z1432,Z5247,Z1432,Z1432⟩,⟨Z2195,(R Z5771 u96 96),Z2195,Z2195⟩⟩,⟨⟨Z176,Z3176,Z7506,Z176⟩,⟨(R Z1068 u17 17),(R (R Z4464 u90 90) u126 126),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1577,(R Z5383 u84 84),Z1577,Z1577⟩,⟨(R u45 Z2332 45),Z6198,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z360,Z3506,Z7663,Z360⟩,⟨Z1189,(R Z4741 u96 96),Z1189,Z1189⟩,⟨Z1852,(R Z5522 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6796,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3682,Z7838,(R u107 Z556 107)⟩,⟨Z1311,(R Z4901 u126 126),Z1311,Z1311⟩,⟨Z2025,(R (R (R Z5645 u90 90) u112 112) u126 126),Z2025,Z2025⟩,⟨(R Z2808 u63 63),Z7116,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2995 u90 90) u126 126),(R Z7339 u16 16),(R u65 Z27 65)⟩,⟨(R u18 Z896 18),Z4212,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1477,Z5294,Z1477,Z1477⟩,⟨(R u43 Z2224 43),(R Z5794 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z231 65),(R u64 Z3281 64),Z7534,(R u65 Z231 65)⟩,⟨(R u18 Z1113 18),(R Z4548 u126 126),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u127 Z1617 127),(R (R Z5415 u84 84) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2499 49),Z6406,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z388,Z3555,Z7700,Z388⟩,⟨Z1207,(R Z4803 u96 96),Z1207,Z1207⟩,⟨Z1877,(R Z5557 u126 126),Z1877,Z1877⟩,⟨Z2662,Z6827,Z2662,Z2662⟩⟩,⟨⟨Z602,Z3733,Z602,Z602⟩,⟨Z1360,(R (R Z4981 u90 90) u96 96),Z1360,Z1360⟩,⟨Z2052,(R Z5678 u126 126),Z2052,Z2052⟩,⟨(R u127 Z2831 127),(R Z7176 u16 16),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u107 Z3045 107),(R Z7358 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z962 u17 17),(R (R Z4306 u84 84) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1504,(R (R Z5330 u84 84) u96 96),Z1504,Z1504⟩,⟨(R u43 Z2246 43),(R Z5828 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3359,Z7574,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1153,(R (R Z4584 u96 96) u126 126),Z1153,Z1153⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z6498,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3589,Z7742,(R u65 Z434 65)⟩,⟨Z1223,(R Z4844 u112 112),Z1223,Z1223⟩,⟨(R u45 Z1905 45),(R (R Z5588 u90 90) u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z637 45),Z3795,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1391,(R (R Z5019 u96 96) u126 126),Z1391,Z1391⟩,⟨Z2068,(R Z5710 u96 96),Z2068,Z2068⟩,⟨Z2853,Z7234,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3102,(R Z7381 u16 16),(R u65 Z130 65)⟩,⟨Z999,(R Z4404 u112 112),Z999,Z999⟩,⟨Z1526,(R Z5360 u84 84),Z1526,Z1526⟩,⟨(R u45 Z2309 45),(R Z5860 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z336,Z3462,Z7637,Z336⟩,⟨Z1170,(R Z4668 u126 126),Z1170,Z1170⟩,⟨Z1781,(R Z5486 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6762,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3619,Z7784,(R u78 Z496 78)⟩,⟨Z1255,Z4872,Z1255,Z1255⟩,⟨(R u70 Z1979 70),(R (R Z5620 u90 90) u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2756,(R Z7057 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z3845,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1415,Z5208,Z1415,Z1415⟩,⟨Z2098,(R Z5750 u126 126),Z2098,Z2098⟩,⟨Z2885,Z7263,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2958,(R Z7326 u16 16),(R u1 Z9 1)⟩,⟨(R Z774 u111 111),(R Z4032 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1439,(R Z5258 u96 96),Z1439,Z1439⟩,⟨Z2203,(R Z5776 u96 96),Z2203,Z2203⟩⟩,⟨⟨(R Z188 u84 84),(R u127 Z3255 127),Z7512,(R Z188 u84 84)⟩,⟨Z1091,(R Z4496 u112 112),Z1091,Z1091⟩,⟨Z1584,(R Z5393 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2360 109),(R Z6250 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z376 u6 6),Z3522,Z7679,(R Z376 u6 6)⟩,⟨Z1193,(R Z4774 u96 96),Z1193,Z1193⟩,⟨Z1859,(R Z5537 u112 112),Z1859,Z1859⟩,⟨Z2626,Z6801,Z2626,Z2626⟩⟩,⟨⟨Z565,Z3688,Z565,Z565⟩,⟨(R u18 Z1315 18),(R (R Z4942 u84 84) u96 96),(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨Z2032,(R Z5658 u112 112),Z2032,Z2032⟩,⟨(R Z2812 u63 63),Z7128,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2999,(R Z7344 u16 16),(R u65 Z31 65)⟩,⟨(R u18 (R Z904 u17 17) 18),Z4224,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1490,(R Z5301 u126 126),Z1490,Z1490⟩,⟨(R u107 Z2229 107),(R Z5805 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 (R Z3286 u63 63) 64),Z7542,(R u65 Z239 65)⟩,⟨Z1130,(R Z4560 u96 96),Z1130,Z1130⟩,⟨Z1627,(R Z5426 u112 112),Z1627,Z1627⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3561,Z7707,(R u70 Z392 70)⟩,⟨Z1211,(R Z4816 u96 96),Z1211,Z1211⟩,⟨Z1881,Z5568,Z1881,Z1881⟩,⟨Z2671,Z6837,Z2671,Z2671⟩⟩,⟨⟨Z608,Z3759,Z608,Z608⟩,⟨Z1371,(R (R Z4989 u90 90) u126 126),Z1371,Z1371⟩,⟨Z2056,(R Z5688 u112 112),Z2056,Z2056⟩,⟨Z2841,(R Z7180 u16 16),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3067,(R Z7364 u16 16),(R u1 Z89 1)⟩,⟨(R Z984 u84 84),(R Z4350 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1510,(R Z5337 u84 84),Z1510,Z1510⟩,⟨(R u43 Z2251 43),(R Z5835 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z307,Z3392,Z7588,Z307⟩,⟨Z1157,Z4600,Z1157,Z1157⟩,⟨Z1742,(R Z5464 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3598,Z7769,Z455⟩,⟨Z1227,(R Z4857 u126 126),Z1227,Z1227⟩,⟨(R u109 Z1930 109),(R (R Z5596 u90 90) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),Z6870,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3811,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1395,(R Z5037 u112 112),Z1395,Z1395⟩,⟨Z2075,(R Z5714 u96 96),Z2075,Z2075⟩,⟨(R u64 Z2858 64),Z7242,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z152,(R u45 Z3115 45),(R Z7388 u16 16),Z152⟩,⟨(R u18 Z1003 18),(R Z4422 u90 90),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1534,(R Z5365 u84 84),Z1534,Z1534⟩,⟨(R u109 Z2314 109),(R Z5869 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z343,Z3467,Z7644,Z343⟩,⟨Z1177,(R Z4688 u126 126),Z1177,Z1177⟩,⟨(R u43 Z1802 43),(R Z5497 u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,(R Z6768 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z509 u90 90),Z3635,Z7789,(R Z509 u90 90)⟩,⟨(R Z1279 u17 17),Z4879,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨(R u70 Z1985 70),(R (R Z5627 u90 90) u112 112),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2764,(R Z7062 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3854,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1419,Z5223,Z1419,Z1419⟩,⟨Z2102,(R Z5757 u96 96),Z2102,Z2102⟩,⟨(R Z2890 u128 128),(R Z7309 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2965,(R Z7330 u16 16),(R u65 Z19 65)⟩,⟨(R u78 Z805 78),(R Z4082 u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R (R Z1462 u90 90) u96 96),(R Z5270 u96 96),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u43 Z2210 43),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R Z192 u84 84),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7522,(R Z192 u84 84)⟩,⟨(R u18 Z1096 18),(R Z4514 u96 96),(R u18 Z1096 18),(R u18 Z1096 18)⟩,⟨(R Z1596 u63 63),(R (R Z5401 u84 84) u126 126),(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6274 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u70 Z380 70),Z3539,Z7688,(R u70 Z380 70)⟩,⟨Z1199,(R Z4785 u84 84),Z1199,Z1199⟩,⟨Z1866,(R Z5544 u96 96),Z1866,Z1866⟩,⟨Z2649,Z6810,Z2649,Z2649⟩⟩,⟨⟨(R Z588 u16 16),Z3708,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1320,Z4955,Z1320,Z1320⟩,⟨(R Z2043 u111 111),(R Z5665 u96 96),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2819,Z7139,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u107 Z3028 107),(R Z7348 u16 16),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 (R Z908 u17 17) 18),(R Z4248 u126 126),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1495,(R Z5308 u126 126),Z1495,Z1495⟩,⟨(R u107 Z2234 107),(R Z5812 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3324,Z7561,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1137 70),(R Z4568 u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u64 Z1634 64),(R (R Z5433 u90 90) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z396,Z3570,Z7721,Z396⟩,⟨Z1215,(R Z4824 u126 126),Z1215,Z1215⟩,⟨Z1885,Z5573,Z1885,Z1885⟩,⟨(R Z2678 u84 84),Z6848,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,⟨Z1381,(R Z5000 u126 126),Z1381,Z1381⟩,⟨Z2060,(R Z5696 u126 126),Z2060,Z2060⟩,⟨(R u64 Z2845 64),(R Z7184 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3087,(R Z7368 u16 16),(R u65 Z115 65)⟩,⟨(R u18 Z990 18),(R Z4370 u90 90),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1516,(R (R Z5344 u84 84) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2272 107),(R (R Z5845 u112 112) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z315,Z3403,Z7599,Z315⟩,⟨Z1161,(R Z4616 u126 126),Z1161,Z1161⟩,⟨Z1768,(R (R Z5468 u96 96) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2528 49),Z6590,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3608,Z7773,(R Z480 u14 14)⟩,⟨Z1243,(R Z4862 u96 96),Z1243,Z1243⟩,⟨Z1946,(R (R Z5608 u90 90) u96 96),Z1946,Z1946⟩,⟨(R u113 Z2726 113),Z6879,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3818,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1401,(R (R Z5049 u112 112) u126 126),Z1401,Z1401⟩,⟨Z2081,(R Z5733 u112 112),Z2081,Z2081⟩,⟨Z2869,Z7251,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z161,(R u109 Z3150 109),(R Z7395 u16 16),Z161⟩,⟨Z1009,(R Z4436 u90 90),Z1009,Z1009⟩,⟨(R Z1544 u14 14),(R (R Z5373 u84 84) u96 96),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z347,Z3493,Z7650,Z347⟩,⟨Z1181,(R Z4698 u112 112),Z1181,Z1181⟩,⟨(R u107 Z1827 107),(R Z5504 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6772 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3653,Z7798,(R u43 Z522 43)⟩,⟨Z1296,(R Z4887 u126 126),Z1296,Z1296⟩,⟨Z1990,(R (R Z5633 u90 90) u112 112),Z1990,Z1990⟩,⟨(R Z2781 u126 126),Z7084,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z724,Z3874,Z724,Z724⟩,⟨Z1424,Z5232,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5762 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7313 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2975,(R Z7335 u16 16),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4104 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1466,(R Z5274 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2216 43),Z5789,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u64 Z3277 64),Z7527,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u18 Z1102 18),(R Z4534 u112 112),(R u18 Z1102 18),(R u18 Z1102 18)⟩,⟨(R u127 Z1613 127),(R (R Z5409 u84 84) u112 112),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u49 Z2491 49),Z6354,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z384,Z3546,Z7695,Z384⟩,⟨Z1203,(R Z4792 u84 84),Z1203,Z1203⟩,⟨Z1873,(R Z5548 u96 96),Z1873,Z1873⟩,⟨Z2653,Z6821,Z2653,Z2653⟩⟩,⟨⟨Z594,Z3716,Z594,Z594⟩,⟨(R u18 Z1325 18),(R Z4964 u126 126),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R Z2048 u111 111),(R Z5669 u96 96),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2823,Z7143,Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u127 (R u107 Z3037 107) 127),(R Z7353 u16 16),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z957 u17 17),(R (R Z4276 u84 84) u96 96),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1499,(R (R Z5317 u84 84) u96 96),Z1499,Z1499⟩,⟨(R (R u107 Z2241 107) u111 111),Z5820,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3337,Z7569,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1149,(R Z4576 u96 96),Z1149,Z1149⟩,⟨(R u64 Z1643 64),(R Z5444 u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2516 113),Z6458,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z404,Z3578,Z7736,Z404⟩,⟨Z1219,(R (R Z4833 u90 90) u112 112),Z1219,Z1219⟩,⟨Z1889,(R (R Z5579 u112 112) u126 126),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6852,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z616,Z3769,Z616,Z616⟩,⟨Z1387,(R Z5013 u96 96),Z1387,Z1387⟩,⟨Z2064,(R Z5703 u126 126),Z2064,Z2064⟩,⟨(R u64 Z2849 64),Z7206,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3098,(R Z7375 u16 16),(R u65 Z125 65)⟩,⟨Z994,Z4388,Z994,Z994⟩,⟨Z1520,(R (R Z5349 u84 84) u90 90),Z1520,Z1520⟩,⟨(R u45 Z2299 45),(R Z5853 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z331,Z3432,Z7608,Z331⟩,⟨Z1165,(R Z4644 u126 126),Z1165,Z1165⟩,⟨Z1775,Z5473,Z1775,Z1775⟩,⟨(R u49 (R u18 Z2532 18) 49),Z6743,(R u49 (R u18 Z2532 18) 49),(R u49 (R u18 Z2532 18) 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3614,Z7778,(R Z485 u14 14)⟩,⟨(R Z1251 u96 96),(R (R Z4866 u96 96) u126 126),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R Z1967 u6 6),(R (R (R Z5612 u90 90) u96 96) u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2749,Z7044,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z703 78),Z3825,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1411,(R Z5201 u84 84),Z1411,Z1411⟩,⟨Z2091,(R Z5743 u112 112),Z2091,Z2091⟩,⟨Z2876,Z7258,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z165,(R u64 Z3169 64),Z7501,Z165⟩,⟨(R Z1063 u17 17),(R (R Z4452 u90 90) u112 112),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1572,(R (R Z5378 u84 84) u96 96),Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z6134,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z351,Z3500,Z7655,Z351⟩,⟨Z1185,(R Z4714 u126 126),Z1185,Z1185⟩,⟨Z1837,(R (R Z5516 u90 90) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6777 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3671,Z7820,(R u107 Z547 107)⟩,⟨(R Z1304 u90 90),(R Z4895 u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2018,(R Z5640 u90 90),Z2018,Z2018⟩,⟨(R Z2785 u126 126),Z7098,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z749 u16 16),Z3881,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1428,(R Z5241 u90 90),Z1428,Z1428⟩,⟨Z2175,(R (R Z5766 u96 96) u126 126),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z7317 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2946,(R Z7323 u16 16),(R u1 Z5 1)⟩,⟨Z767,(R Z4012 u96 96),Z767,Z767⟩,⟨Z1433,(R Z5248 u96 96),Z1433,Z1433⟩,⟨Z2198,(R (R Z5772 u96 96) u126 126),Z2198,Z2198⟩⟩,⟨⟨Z178,Z3183,Z7507,Z178⟩,⟨Z1070,(R Z4474 u96 96),Z1070,Z1070⟩,⟨Z1578,(R (R Z5385 u84 84) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z6238 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z363,Z3517,Z7667,Z363⟩,⟨Z1190,(R Z4746 u112 112),Z1190,Z1190⟩,⟨Z1853,(R Z5527 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6797,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3683,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u18 Z1312 18),(R Z4932 u112 112),(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨Z2026,(R (R Z5648 u90 90) u126 126),Z2026,Z2026⟩,⟨(R Z2809 u63 63),Z7118,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2996 u90 90),(R Z7340 u16 16),(R u65 Z28 65)⟩,⟨(R u18 Z898 18),(R Z4214 u96 96),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1487,Z5295,Z1487,Z1487⟩,⟨(R u43 Z2225 43),(R Z5797 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3282 64),Z7535,(R u65 Z232 65)⟩,⟨(R u70 Z1124 70),(R Z4554 u96 96),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u127 Z1618 127),(R Z5418 u90 90),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 (R Z2505 u17 17) 49),Z6410,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨Z389,Z3557,Z7701,Z389⟩,⟨Z1208,(R Z4808 u112 112),Z1208,Z1208⟩,⟨Z1878,(R Z5561 u112 112),Z1878,Z1878⟩,⟨Z2665,Z6830,Z2665,Z2665⟩⟩,⟨⟨Z603,Z3735,Z603,Z603⟩,⟨Z1361,(R Z4985 u90 90),Z1361,Z1361⟩,⟨Z2053,(R Z5682 u112 112),Z2053,Z2053⟩,⟨(R u127 Z2833 127),(R Z7177 u16 16),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R Z7360 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,(R (R Z4308 u84 84) u126 126),Z979,Z979⟩,⟨Z1505,(R Z5333 u84 84),Z1505,Z1505⟩,⟨(R u43 Z2247 43),(R Z5829 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u70 Z296 70),Z3382,Z7576,(R u70 Z296 70)⟩,⟨Z1154,Z4590,Z1154,Z1154⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5459 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z6526,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3591,Z7746,(R u65 Z440 65)⟩,⟨Z1224,(R Z4847 u126 126),Z1224,Z1224⟩,⟨Z1913,(R Z5592 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2712 113),Z6858,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3799,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1392,(R Z5024 u112 112),Z1392,Z1392⟩,⟨Z2069,(R Z5711 u96 96),Z2069,Z2069⟩,⟨(R u64 Z2854 64),Z7236,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨Z139,(R Z3103 u128 128),(R Z7383 u16 16),Z139⟩,⟨(R u18 Z1000 18),Z4408,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1528,(R (R Z5361 u84 84) u126 126),Z1528,Z1528⟩,⟨(R u45 Z2310 45),(R Z5863 u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z340,Z3463,Z7639,Z340⟩,⟨Z1173,(R Z4676 u112 112),Z1173,Z1173⟩,⟨Z1782,(R Z5489 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6765 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3620,Z7785,(R u78 Z498 78)⟩,⟨(R Z1275 u17 17),(R Z4874 u126 126),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1981,(R Z5622 u90 90),Z1981,Z1981⟩,⟨Z2757,(R Z7058 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3847,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1416,(R Z5212 u96 96),Z1416,Z1416⟩,⟨(R Z2099 u112 112),(R Z5754 u96 96),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2887 u128 128),Z7281,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2959,(R Z7327 u16 16),(R u1 Z12 1)⟩,⟨(R Z775 u111 111),Z4036,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1449,(R Z5263 u112 112),Z1449,Z1449⟩,⟨Z2204,(R (R Z5777 u96 96) u126 126),Z2204,Z2204⟩⟩,⟨⟨Z189,(R (R u127 (R Z3258 u111 111) 127) u128 128),Z7513,Z189⟩,⟨Z1093,Z4502,Z1093,Z1093⟩,⟨Z1586,(R (R Z5395 u84 84) u126 126),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6258 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3524,Z7680,(R (R Z377 u6 6) u16 16)⟩,⟨Z1194,(R Z4779 u112 112),Z1194,Z1194⟩,⟨Z1862,(R Z5540 u126 126),Z1862,Z1862⟩,⟨Z2628,Z6803,Z2628,Z2628⟩⟩,⟨⟨Z579,Z3691,Z579,Z579⟩,⟨(R u18 Z1316 18),(R (R Z4947 u84 84) u112 112),(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨Z2035,(R Z5661 u126 126),Z2035,Z2035⟩,⟨(R u127 Z2815 127),Z7131,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z3009 43),(R Z7345 u16 16),(R u65 Z32 65)⟩,⟨(R u18 (R Z905 u17 17) 18),(R Z4234 u112 112),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1492,(R Z5303 u112 112),Z1492,Z1492⟩,⟨(R u107 Z2230 107),(R Z5807 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3317,Z7546,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1131 70),(R Z4562 u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u64 Z1629 64),(R Z5429 u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2509 113),Z6426,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3563,Z7708,(R u70 Z393 70)⟩,⟨Z1212,(R Z4821 u112 112),Z1212,Z1212⟩,⟨Z1882,Z5569,Z1882,Z1882⟩,⟨Z2675,Z6839,Z2675,Z2675⟩⟩,⟨⟨Z609,Z3760,Z609,Z609⟩,⟨Z1375,(R Z4992 u96 96),Z1375,Z1375⟩,⟨Z2057,(R Z5691 u126 126),Z2057,Z2057⟩,⟨(R u64 Z2842 64),(R Z7181 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3070 64),(R Z7365 u16 16),(R u1 Z91 1)⟩,⟨(R Z985 u84 84),(R Z4352 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1513,(R (R Z5338 u84 84) u126 126),Z1513,Z1513⟩,⟨(R u43 Z2252 43),(R Z5841 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z308,Z3394,Z7593,Z308⟩,⟨Z1158,(R Z4604 u112 112),Z1158,Z1158⟩,⟨Z1754,(R Z5465 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6585,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3601,Z7770,Z459⟩,⟨Z1230,(R Z4859 u96 96),Z1230,Z1230⟩,⟨(R u109 Z1931 109),(R (R Z5598 u90 90) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),Z6871,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3813,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1397,(R Z5040 u126 126),Z1397,Z1397⟩,⟨Z2076,(R (R Z5715 u96 96) u126 126),Z2076,Z2076⟩,⟨Z2859,Z7244,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z158,(R u127 (R u109 Z3143 109) 127),(R Z7390 u16 16),Z158⟩,⟨(R u18 Z1004 18),(R (R Z4430 u90 90) u96 96),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1537,(R Z5366 u84 84),Z1537,Z1537⟩,⟨(R u109 Z2315 109),Z5903,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z344,Z3488,Z7646,Z344⟩,⟨Z1178,(R Z4694 u112 112),Z1178,Z1178⟩,⟨(R u107 Z1815 107),(R Z5499 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R Z6769 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3637,Z7791,Z512⟩,⟨(R Z1280 u17 17),(R Z4884 u112 112),(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z1986,(R Z5629 u90 90),Z1986,Z1986⟩,⟨Z2772,(R Z7063 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z716 78),Z3861,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1421,Z5224,Z1421,Z1421⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5758 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u128 128),(R Z7310 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2968,(R Z7332 u16 16),(R u65 Z20 65)⟩,⟨Z808,(R Z4084 u96 96),Z808,Z808⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z5271 u96 96),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R u43 Z2212 43),(R Z5783 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R Z193 u84 84),(R u127 (R Z3263 u111 111) 127),Z7523,(R Z193 u84 84)⟩,⟨Z1097,(R Z4516 u96 96),Z1097,Z1097⟩,⟨(R Z1598 u63 63),(R (R Z5403 u84 84) u112 112),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u70 Z381 70),Z3540,Z7691,(R u70 Z381 70)⟩,⟨Z1200,(R (R Z4789 u84 84) u96 96),Z1200,Z1200⟩,⟨Z1867,(R Z5545 u96 96),Z1867,Z1867⟩,⟨Z2650,Z6812,Z2650,Z2650⟩⟩,⟨⟨(R Z590 u16 16),Z3712,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u18 Z1321 18),(R Z4956 u96 96),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R Z2044 u111 111),(R Z5666 u96 96),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2820,Z7140,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R u107 Z3031 107) 127),(R Z7349 u16 16),(R u1 Z39 1)⟩,⟨Z936,(R (R Z4262 u84 84) u90 90),Z936,Z936⟩,⟨Z1496,(R Z5310 u126 126),Z1496,Z1496⟩,⟨(R u107 Z2238 107),(R Z5814 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3326,Z7562,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1141 70),(R (R Z4570 u96 96) u112 112),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1636,(R (R Z5438 u90 90) u112 112),Z1636,Z1636⟩,⟨(R u113 Z2513 113),Z6442,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z397,Z3572,Z7733,Z397⟩,⟨Z1216,(R (R Z4828 u90 90) u96 96),Z1216,Z1216⟩,⟨Z1886,(R Z5575 u126 126),Z1886,Z1886⟩,⟨(R Z2679 u84 84),Z6849,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z613,Z3764,Z613,Z613⟩,⟨Z1382,(R Z5007 u112 112),Z1382,Z1382⟩,⟨Z2061,(R Z5698 u112 112),Z2061,Z2061⟩,⟨Z2846,(R Z7185 u16 16),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3092,(R Z7372 u16 16),(R u65 Z116 65)⟩,⟨(R u18 Z991 18),Z4376,(R u18 Z991 18),(R u18 Z991 18)⟩,⟨Z1517,(R (R Z5345 u84 84) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2276 107),Z5847,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z320,Z3413,Z7600,Z320⟩,⟨Z1162,Z4624,Z1162,Z1162⟩,⟨Z1769,(R Z5469 u96 96),Z1769,Z1769⟩,⟨(R u49 (R u18 Z2529 18) 49),Z6734,(R u49 (R u18 Z2529 18) 49),(R u49 (R u18 Z2529 18) 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3610,Z7774,(R Z481 u14 14)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z4863 u96 96) u112 112),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z1955,(R (R Z5609 u90 90) u96 96),Z1955,Z1955⟩,⟨Z2731,(R Z7037 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z664 109),Z3820,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1403,(R Z5052 u126 126),Z1403,Z1403⟩,⟨Z2082,(R Z5736 u126 126),Z2082,Z2082⟩,⟨Z2870,Z7253,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z162,(R u109 Z3151 109),Z7489,Z162⟩,⟨Z1042,(R Z4442 u90 90),Z1042,Z1042⟩,⟨(R Z1545 u14 14),(R (R Z5374 u84 84) u96 96),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 Z2324 109),Z6022,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z348,Z3495,Z7652,Z348⟩,⟨Z1182,(R Z4700 u112 112),Z1182,Z1182⟩,⟨(R u107 Z1828 107),(R Z5506 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6773 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3654,Z7803,(R u43 Z531 43)⟩,⟨Z1299,(R Z4889 u112 112),Z1299,Z1299⟩,⟨Z1996,(R (R Z5636 u90 90) u126 126),Z1996,Z1996⟩,⟨(R Z2782 u126 126),Z7085,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z3875,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,(R Z5233 u126 126),Z1425,Z1425⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5763 u96 96) u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,(R Z7314 u16 16),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2986,(R Z7336 u16 16),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4114 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1467,(R (R Z5275 u96 96) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2218 43),(R Z5791 u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R u64 Z3278 64),Z7531,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1104,(R Z4536 u112 112),Z1104,Z1104⟩,⟨(R u127 Z1614 127),(R (R (R Z5410 u84 84) u112 112) u126 126),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z385,Z3547,Z7697,Z385⟩,⟨Z1204,(R (R Z4794 u84 84) u112 112),Z1204,Z1204⟩,⟨Z1874,(R (R Z5549 u96 96) u126 126),Z1874,Z1874⟩,⟨Z2654,Z6823,Z2654,Z2654⟩⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,⟨Z1326,(R Z4974 u112 112),Z1326,Z1326⟩,⟨Z2049,(R (R Z5670 u96 96) u126 126),Z2049,Z2049⟩,⟨(R u127 Z2827 127),Z7167,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u107 Z3041 107),(R Z7354 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z958 u17 17),(R Z4278 u84 84),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1500,(R (R Z5322 u84 84) u112 112),Z1500,Z1500⟩,⟨Z2242,(R Z5821 u126 126),Z2242,Z2242⟩⟩,⟨⟨(R u70 Z289 70),Z3352,Z7570,(R u70 Z289 70)⟩,⟨Z1150,(R Z4578 u96 96),Z1150,Z1150⟩,⟨(R Z1646 u16 16),Z5448,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2517 113),Z6459,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z406,Z3581,Z7737,Z406⟩,⟨Z1220,(R Z4835 u90 90),Z1220,Z1220⟩,⟨Z1890,Z5581,Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6853,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z617,Z3774,Z617,Z617⟩,⟨Z1388,(R (R Z5016 u96 96) u112 112),Z1388,Z1388⟩,⟨Z2065,(R Z5705 u126 126),Z2065,Z2065⟩,⟨Z2850,Z7217,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3099 u128 128),(R Z7377 u16 16),(R u65 Z126 65)⟩,⟨Z995,Z4390,Z995,Z995⟩,⟨Z1521,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1521,Z1521⟩,⟨(R u45 Z2300 45),(R Z5854 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z333,Z3433,Z7630,Z333⟩,⟨Z1166,(R Z4654 u112 112),Z1166,Z1166⟩,⟨Z1778,(R Z5476 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z6748 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3615,Z7779,(R u78 Z486 78)⟩,⟨(R (R Z1252 u84 84) u96 96),Z4868,(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R u70 Z1973 70),(R (R Z5613 u90 90) u96 96),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2750,(R Z7054 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3830,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1412,(R (R Z5203 u84 84) u112 112),Z1412,Z1412⟩,⟨Z2094,(R Z5744 u112 112),Z2094,Z2094⟩,⟨Z2878,Z7259,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z166,(R u64 Z3171 64),Z7502,Z166⟩,⟨(R Z1064 u17 17),(R Z4456 u90 90),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1573,(R (R Z5379 u84 84) u96 96),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6170 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z352,Z3501,Z7656,Z352⟩,⟨Z1186,(R Z4716 u126 126),Z1186,Z1186⟩,⟨Z1841,(R Z5517 u90 90),Z1841,Z1841⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3672,Z7833,(R u107 Z548 107)⟩,⟨(R Z1305 u90 90),(R (R Z4896 u112 112) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2020,(R (R Z5641 u90 90) u126 126),Z2020,Z2020⟩,⟨(R Z2786 u126 126),Z7108,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z750,Z3889,Z750,Z750⟩,⟨Z1429,(R (R Z5242 u90 90) u112 112),Z1429,Z1429⟩,⟨Z2176,(R Z5768 u96 96),Z2176,Z2176⟩,⟨(R u113 Z2930 113),(R Z7318 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2953,(R Z7324 u16 16),(R u1 Z7 1)⟩,⟨(R Z772 u111 111),Z4018,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1434,(R Z5253 u112 112),Z1434,Z1434⟩,⟨Z2201,(R (R Z5774 u96 96) u112 112),Z2201,Z2201⟩⟩,⟨⟨Z182,(R u127 Z3250 127),Z7508,Z182⟩,⟨Z1089,(R Z4476 u96 96),Z1089,Z1089⟩,⟨Z1580,(R (R Z5388 u84 84) u126 126),Z1580,Z1580⟩,⟨(R u45 Z2335 45),(R Z6242 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z372,Z3519,Z7673,Z372⟩,⟨Z1191,(R Z4749 u126 126),Z1191,Z1191⟩,⟨Z1856,(R Z5530 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6798,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3684,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1313,(R (R Z4939 u84 84) u90 90),Z1313,Z1313⟩,⟨Z2028,(R (R Z5650 u90 90) u126 126),Z2028,Z2028⟩,⟨Z2810,Z7119,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2997 u90 90) u126 126),(R Z7341 u16 16),(R u65 Z29 65)⟩,⟨(R u18 Z900 18),(R Z4216 u96 96),(R u18 Z900 18),(R u18 Z900 18)⟩,⟨Z1488,(R Z5296 u126 126),Z1488,Z1488⟩,⟨(R u107 Z2226 107),Z5798,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3283 64),Z7536,(R u65 Z233 65)⟩,⟨Z1125,(R Z4556 u96 96),Z1125,Z1125⟩,⟨(R Z1619 u96 96),Z5420,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2506 113),Z6414,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3559,Z7703,(R u70 Z390 70)⟩,⟨Z1209,Z4809,Z1209,Z1209⟩,⟨Z1879,Z5562,Z1879,Z1879⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨Z605,Z3756,Z605,Z605⟩,⟨Z1362,(R (R Z4986 u90 90) u112 112),Z1362,Z1362⟩,⟨Z2054,Z5684,Z2054,Z2054⟩,⟨Z2836,(R Z7178 u16 16),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3063 64),(R Z7362 u16 16),(R u65 Z70 65)⟩,⟨Z981,(R Z4330 u96 96),Z981,Z981⟩,⟨Z1506,(R (R Z5335 u84 84) u112 112),Z1506,Z1506⟩,⟨(R u43 Z2248 43),(R (R Z5830 u112 112) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z300,Z3384,Z7578,Z300⟩,⟨Z1155,Z4592,Z1155,Z1155⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5461,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z6545,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3593,Z7755,(R u65 Z446 65)⟩,⟨Z1225,(R Z4849 u96 96),Z1225,Z1225⟩,⟨(R u109 Z1918 109),(R (R Z5593 u90 90) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z6863,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3800,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1393,(R Z5027 u126 126),Z1393,Z1393⟩,⟨Z2072,(R (R Z5712 u96 96) u112 112),Z2072,Z2072⟩,⟨(R u64 Z2855 64),Z7238,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨Z141,(R Z3104 u128 128),(R Z7384 u16 16),Z141⟩,⟨(R u18 Z1001 18),(R Z4414 u126 126),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1530,(R (R Z5363 u84 84) u96 96),Z1530,Z1530⟩,⟨(R u45 Z2311 45),(R (R Z5864 u112 112) u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z341,Z3464,Z7641,Z341⟩,⟨Z1175,Z4680,Z1175,Z1175⟩,⟨Z1784,(R Z5492 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R Z6766 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z500,Z3632,Z7787,Z500⟩,⟨(R Z1276 u17 17),Z4876,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u70 Z1982 70),(R (R Z5623 u90 90) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2759,(R Z7059 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z713 78),Z3848,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1417,(R Z5217 u112 112),Z1417,Z1417⟩,⟨(R Z2100 u112 112),(R Z5755 u96 96),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2888 u128 128),(R Z7307 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2962,(R Z7328 u16 16),(R u1 Z16 1)⟩,⟨(R Z776 u111 111),(R Z4042 u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R Z5266 u126 126),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨Z2205,(R (R Z5779 u96 96) u112 112),Z2205,Z2205⟩⟩,⟨⟨(R Z190 u84 84),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7514,(R Z190 u84 84)⟩,⟨Z1094,(R Z4506 u126 126),Z1094,Z1094⟩,⟨Z1589,(R (R Z5398 u84 84) u112 112),Z1589,Z1589⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6262 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3525,Z7682,(R Z378 u16 16)⟩,⟨Z1196,Z4781,Z1196,Z1196⟩,⟨Z1863,(R Z5542 u96 96),Z1863,Z1863⟩,⟨Z2647,Z6806,Z2647,Z2647⟩⟩,⟨⟨(R Z586 u16 16),Z3694,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1317,(R Z4949 u84 84),Z1317,Z1317⟩,⟨Z2038,(R Z5663 u96 96),Z2038,Z2038⟩,⟨Z2817,Z7137,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z3015 43),(R Z7346 u16 16),(R u65 Z34 65)⟩,⟨(R u18 (R Z906 u17 17) 18),(R Z4236 u112 112),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1493,(R Z5304 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2232 107),(R Z5808 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u70 Z276 70),Z3318,Z7552,(R u70 Z276 70)⟩,⟨(R u70 Z1135 70),(R Z4564 u96 96),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1630,(R Z5431 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2510 113),Z6430,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3564,Z7710,(R u70 Z394 70)⟩,⟨Z1213,Z4822,Z1213,Z1213⟩,⟨Z1883,(R Z5570 u126 126),Z1883,Z1883⟩,⟨(R Z2676 u84 84),Z6842,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z610,Z3761,Z610,Z610⟩,⟨Z1377,(R Z4997 u112 112),Z1377,Z1377⟩,⟨Z2058,(R Z5693 u112 112),Z2058,Z2058⟩,⟨Z2843,(R Z7182 u16 16),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3080,(R Z7366 u16 16),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),(R Z4362 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1514,(R (R Z5341 u84 84) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2270 107),(R Z5843 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z309,Z3395,Z7597,Z309⟩,⟨Z1159,Z4608,Z1159,Z1159⟩,⟨Z1755,(R Z5466 u96 96),Z1755,Z1755⟩,⟨(R u49 (R u18 Z2526 18) 49),Z6586,(R u49 (R u18 Z2526 18) 49),(R u49 (R u18 Z2526 18) 49)⟩⟩,⟨⟨Z474,Z3602,Z7771,Z474⟩,⟨Z1231,(R Z4860 u96 96),Z1231,Z1231⟩,⟨Z1939,(R (R Z5603 u90 90) u112 112),Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6872,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3816,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1398,(R Z5042 u112 112),Z1398,Z1398⟩,⟨Z2078,(R Z5723 u126 126),Z2078,Z2078⟩,⟨(R u64 Z2860 64),Z7246,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z159,(R u127 (R u109 Z3145 109) 127),(R Z7392 u16 16),Z159⟩,⟨(R u18 Z1005 18),(R (R Z4432 u90 90) u96 96),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R Z1540 u14 14),(R (R Z5368 u84 84) u112 112),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z345,Z3489,Z7647,Z345⟩,⟨Z1179,(R Z4695 u112 112),Z1179,Z1179⟩,⟨(R u107 Z1818 107),(R Z5500 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2577 49),(R Z6770 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3639,Z7792,(R u43 Z519 43)⟩,⟨Z1292,Z4885,Z1292,Z1292⟩,⟨(R u70 Z1988 70),(R (R Z5630 u90 90) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2773,(R Z7064 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3866,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1422,(R Z5225 u96 96),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5759 u96 96) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2892 u128 128),(R Z7311 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2970,(R Z7333 u16 16),(R u65 Z21 65)⟩,⟨(R u78 Z814 78),Z4088,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R Z1464 u84 84) u96 96),(R (R Z5272 u96 96) u112 112),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨(R u43 Z2213 43),(R (R Z5784 u96 96) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z194,(R u64 Z3275 64),Z7525,Z194⟩,⟨Z1099,Z4520,Z1099,Z1099⟩,⟨Z1610,(R (R Z5406 u84 84) u126 126),Z1610,Z1610⟩,⟨(R Z2457 u16 16),(R Z6286 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u70 Z382 70),Z3542,Z7693,(R u70 Z382 70)⟩,⟨Z1201,(R Z4790 u84 84),Z1201,Z1201⟩,⟨Z1869,(R (R Z5546 u96 96) u112 112),Z1869,Z1869⟩,⟨Z2651,Z6819,Z2651,Z2651⟩⟩,⟨⟨(R Z591 u16 16),Z3713,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u18 Z1322 18),Z4957,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R Z2046 u111 111),(R (R Z5667 u96 96) u112 112),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2821 127),Z7141,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u107 Z3033 107),(R Z7350 u16 16),(R u18 (R u1 Z43 1) 18)⟩,⟨Z941,(R Z4266 u84 84),Z941,Z941⟩,⟨Z1497,(R (R Z5314 u84 84) u90 90),Z1497,Z1497⟩,⟨(R u107 Z2239 107),(R Z5818 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u70 Z285 70),Z3327,Z7564,(R u70 Z285 70)⟩,⟨(R Z1143 u82 82),(R (R Z4572 u96 96) u112 112),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u64 Z1638 64),(R (R Z5441 u90 90) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2514 113),Z6454,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z398,Z3574,Z7734,Z398⟩,⟨Z1217,(R Z4829 u90 90),Z1217,Z1217⟩,⟨Z1887,(R Z5577 u112 112),Z1887,Z1887⟩,⟨(R Z2680 u84 84),Z6850,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z614,Z3765,Z614,Z614⟩,⟨Z1383,(R Z5010 u126 126),Z1383,Z1383⟩,⟨Z2062,(R Z5699 u112 112),Z2062,Z2062⟩,⟨Z2847,(R Z7186 u16 16),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3093,(R Z7373 u16 16),(R u65 Z117 65)⟩,⟨(R u18 Z992 18),(R Z4382 u96 96),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1518,(R (R Z5346 u84 84) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2277 107),(R Z5848 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z323,Z3417,Z7601,Z323⟩,⟨Z1163,(R Z4630 u112 112),Z1163,Z1163⟩,⟨Z1772,(R Z5470 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2530 49),Z6739,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3612,Z7776,Z483⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z4864 u96 96),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1964,(R (R Z5610 u90 90) u96 96),Z1964,Z1964⟩,⟨Z2734,Z7039,Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z3821,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1409,(R Z5054 u126 126),Z1409,Z1409⟩,⟨Z2085,(R Z5738 u112 112),Z2085,Z2085⟩,⟨Z2872,Z7255,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z163,(R u64 Z3160 64),Z7492,Z163⟩,⟨Z1056,(R Z4444 u90 90),Z1056,Z1056⟩,⟨(R u78 Z1553 78),(R (R Z5375 u84 84) u96 96),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z349,Z3496,Z7653,Z349⟩,⟨Z1183,(R (R Z4702 u112 112) u126 126),Z1183,Z1183⟩,⟨(R u107 Z1830 107),(R Z5510 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2591 49),(R Z6774 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3656,Z7806,(R u107 Z542 107)⟩,⟨(R Z1301 u90 90),(R Z4892 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2006,(R (R Z5638 u90 90) u112 112),Z2006,Z2006⟩,⟨Z2783,Z7086,Z2783,Z2783⟩⟩,⟨⟨(R Z747 u16 16),Z3878,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1426,(R Z5236 u90 90),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5764 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7315 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2993 u126 126),(R Z7337 u16 16),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4116 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1468,(R Z5283 u126 126),Z1468,Z1468⟩,⟨(R u43 Z2222 43),Z5792,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u64 Z3279 64),Z7532,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u18 Z1106 18),Z4540,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1615,(R Z5412 u84 84),Z1615,Z1615⟩,⟨(R u49 Z2495 49),Z6386,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z386,Z3551,Z7698,Z386⟩,⟨Z1205,(R Z4795 u84 84),Z1205,Z1205⟩,⟨Z1875,Z5555,Z1875,Z1875⟩,⟨Z2659,Z6824,Z2659,Z2659⟩⟩,⟨⟨Z597,Z3719,Z597,Z597⟩,⟨(R u18 Z1327 18),Z4975,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2050,(R Z5675 u112 112),Z2050,Z2050⟩,⟨(R u127 Z2828 127),(R Z7174 u16 16),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u107 Z3042 107) 127),(R Z7356 u16 16),(R u65 Z63 65)⟩,⟨(R Z959 u17 17),(R (R Z4294 u84 84) u112 112),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1501,(R (R Z5325 u84 84) u126 126),Z1501,Z1501⟩,⟨(R u43 Z2243 43),(R Z5823 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3353,Z7572,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1151,(R Z4580 u96 96),Z1151,Z1151⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5449 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3582,Z7738,(R u1 Z414 1)⟩,⟨Z1221,(R (R Z4836 u90 90) u126 126),Z1221,Z1221⟩,⟨(R u45 Z1892 45),(R Z5582 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6854,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z618,Z3793,Z618,Z618⟩,⟨Z1389,(R Z5017 u96 96),Z1389,Z1389⟩,⟨Z2066,(R Z5708 u96 96),Z2066,Z2066⟩,⟨(R u64 Z2851 64),Z7227,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3100 u128 128),(R Z7378 u16 16),(R u65 Z127 65)⟩,⟨Z996,Z4392,Z996,Z996⟩,⟨Z1523,(R (R Z5353 u84 84) u96 96),Z1523,Z1523⟩,⟨(R u45 Z2301 45),(R (R Z5855 u112 112) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z334,Z3434,Z7633,Z334⟩,⟨Z1167,(R Z4656 u112 112),Z1167,Z1167⟩,⟨Z1779,(R Z5479 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z6755,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3616,Z7782,Z489⟩,⟨(R (R Z1253 u84 84) u96 96),Z4869,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z1975,(R (R Z5614 u90 90) u96 96),Z1975,Z1975⟩,⟨Z2754,(R Z7055 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3835,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1413,(R Z5204 u84 84),Z1413,Z1413⟩,⟨(R Z2096 u112 112),(R (R Z5745 u112 112) u126 126),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2879,Z7260,Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z167,(R u64 Z3173 64),Z7503,Z167⟩,⟨(R Z1065 u17 17),(R Z4460 u90 90),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1574,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1574,Z1574⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z353,Z3503,Z7657,Z353⟩,⟨Z1187,(R Z4722 u126 126),Z1187,Z1187⟩,⟨Z1849,(R (R Z5519 u90 90) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6794,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3675,Z7834,(R u107 Z551 107)⟩,⟨Z1306,Z4898,Z1306,Z1306⟩,⟨Z2021,(R (R Z5643 u90 90) u112 112),Z2021,Z2021⟩,⟨Z2787,Z7109,Z2787,Z2787⟩⟩,⟨⟨Z755,(R Z3986 u84 84),Z755,Z755⟩,⟨Z1430,(R Z5244 u90 90),Z1430,Z1430⟩,⟨Z2177,(R (R Z5769 u96 96) u112 112),Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7320 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38780 ok38780)
