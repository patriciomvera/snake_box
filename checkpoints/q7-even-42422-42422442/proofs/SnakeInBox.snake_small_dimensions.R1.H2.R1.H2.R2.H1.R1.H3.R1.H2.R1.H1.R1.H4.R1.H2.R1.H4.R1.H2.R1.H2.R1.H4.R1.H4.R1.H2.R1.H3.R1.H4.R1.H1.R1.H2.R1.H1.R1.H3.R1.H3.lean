import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 1053944579064422538) (lf 139650862661696) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 128106595147973) (lf 7674638261661448142890) (lf 128106595147973) (lf 128106595147973)) (lf 7449976939)) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695672361) (lf 1062965522348212272) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 9003074055346641010738) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946225)) (node (node (lf 12282224791) (lf 112163071557696) (lf 12282224791) (lf 12282224791)) (node (lf 12416639143) (lf 1071931485487333384) (lf 12416639143) (lf 12416639143)) (lf 5973385289) (lf 1040503)) (node (node (lf 1035923583082487942) (lf 105564391079976) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 17114292383) (lf 7674611236765148987428) (lf 17114292383) (lf 17114292383)) (lf 1892581) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 950352988990685192) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 1062942977796046890) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429734148749317144652)) (node (node (lf 1679493) (lf 1245208) (lf 1679493) (lf 1679493)) (node (lf 132503030833321) (lf 127557509644348) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 9445795916415010439224) (lf 132505178579145) (lf 132505178579145)) (lf 111225898279995991998988336)) (node (node (lf 828746454143238280) (lf 123159127523406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655849) (lf 8707628892800135020558) (lf 3825655849) (lf 3825655849)) (lf 1007691) (lf 8657903673)) (node (node (lf 57727649128485) (lf 100067101294636) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362543153) (lf 8781451909986754379812) (lf 4362543153) (lf 4362543153)) (lf 7852564517) (lf 3391763))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 1004399484933111844) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504266) (lf 828759092486406192) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1957999)) (node (node (lf 783713206178758790) (lf 112161460944936) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094107699) (lf 1153051261945249900) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632852) (lf 1153049056546455612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419347121)) (node (node (lf 14765211796) (lf 92369177608216) (lf 14765211796) (lf 14765211796)) (node (lf 105565532782744) (lf 9003074035555431710734) (lf 105565532782744) (lf 105565532782744)) (lf 9224371956932425629850) (lf 2089087)) (node (node (lf 128105521160359) (lf 139649654702126) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 8707800041680603316260) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 1044957720237375526) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 8781713125362212110384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192058031)) (node (node (lf 14295408787) (lf 113261375242286) (lf 14295408787) (lf 14295408787)) (node (lf 4093943829) (lf 6789167505832317108232) (lf 4093943829) (lf 4093943829)) (node (lf 1827033) (lf 9445831973799331790956) (lf 1827033) (lf 1827033)) (lf 16443662515)) (node (node (lf 125355601207428) (lf 8855193846986918133790) (lf 125355601207428) (lf 125355601207428)) (node (lf 1423172670715281452) (lf 882786895388966932) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 1827023) (lf 70927023743073)) (node (node (lf 8560118009301034123400) (lf 139650191573046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893165191) (lf 9445525690541763067942) (lf 13893165191) (lf 13893165191)) (lf 7047028777) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 131954818023496) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 9002803834970951778346) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235)) (node (node (lf 1171595) (lf 3506559) (lf 1171595) (lf 1171595)) (node (lf 91882494649641645491191848) (lf 1153044111965552688) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750395977) (lf 1044936275599523896) (lf 53331750395977) (lf 53331750395977)) (lf 70926084202577)) (node (node (lf 1677893641) (lf 1572928) (lf 1677893641) (lf 1677893641)) (node (lf 12282388647) (lf 9003056017858387312648) (lf 12282388647) (lf 12282388647)) (lf 794713) (lf 8523800631)) (node (node (lf 26940786663461) (lf 8855355982071061905448) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114194079) (lf 9002776810074652622884) (lf 17114194079) (lf 17114194079)) (lf 1990887) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 950340894765252622) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 8707746001783609655338) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429734148748914294828)) (node (node (lf 25840603750411) (lf 105563719991326) (lf 25840603750411) (lf 25840603750411)) (node (lf 1080961229026328744) (lf 129749620613180) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823360118984) (lf 1062957271447273532) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107217)) (node (node (lf 972878684850667656) (lf 1736788) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 466969) (lf 801718803024461838) (lf 466969) (lf 466969)) (lf 1810635) (lf 13872483031964266987576)) (node (node (lf 31339370061833) (lf 116559775957036) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806492703664571351088) (lf 8560118002699601379364) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15638241477) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510375) (lf 122606552842276) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480331) (lf 9445561724836340236336) (lf 15906480331) (lf 15906480331)) (lf 61030076637231)) (node (node (lf 927837191354310790) (lf 1376296) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094058533) (lf 6272631650169745866760) (lf 4094058533) (lf 4094058533)) (node (lf 134704470204565) (lf 1099009158747635772) (lf 134704470204565) (lf 134704470204565)) (lf 132506789224625)) (node (node (lf 10671546511) (lf 102264782405656) (lf 10671546511) (lf 10671546511)) (node (lf 11585104749883086422042) (lf 9002749779680795328532) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6241820749) (lf 14093884496544902529118)) (node (node (lf 128104984289445) (lf 9371783759039157452854) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 9003056033251550101540) (lf 117111747289221) (lf 117111747289221)) (lf 6912794663) (lf 3326251))) (node (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419407) (lf 950360687853895722) (lf 11745419407) (lf 11745419407)) (node (lf 114912858300559) (lf 828760191998033970) (lf 114912858300559) (lf 114912858300559)) (lf 140203773452495)) (node (node (lf 954846693886673028) (lf 109963377180726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950966112276) (lf 8560081958509419560968) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 1728711) (lf 9224480056519836713138)) (node (node (lf 10846928735012546469894) (lf 109961766567966) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114341563) (lf 1098959680723976212) (lf 17114341563) (lf 17114341563)) (lf 8657838161) (lf 8657969217)) (node (node (lf 10994520702001000833034) (lf 123157785346106) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57729796874311) (lf 882796790993616934) (lf 57729796874311) (lf 57729796874311)) (lf 128108608430249) (lf 3178813)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 116562057658446) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906181) (lf 828755793951522858) (lf 128107668906181) (lf 128107668906181)) (lf 16846282987)) (node (node (lf 10403045515) (lf 95667712540696) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333661736) (lf 116010825252920) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12396716465226540220488) (lf 1153022668267028536) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 62129722695761)) (node (node (lf 84628054252196339615170568) (lf 131954818023496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 6272631653468280750094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368585) (lf 17114783927)) (node (node (lf 31339370061863) (lf 123156577386536) (lf 31339370061863) (lf 31339370061863)) (node (lf 1144019870952046750) (lf 7674638258362913259556) (lf 1144019870952046750) (lf 1144019870952046750)) (lf 7315726437) (lf 3227913))) (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 116008006680590) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 9003056036550084984874) (lf 15772262603) (lf 15772262603)) (lf 132507057823917)) (node (node (lf 9961593105863866925062) (lf 123155906297886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3959873587) (lf 134155384815676) (lf 3959873587) (lf 3959873587)) (node (lf 696403) (lf 1044949469739221052) (lf 696403) (lf 696403)) (lf 132507192074417)) (node (node (lf 1269907) (lf 1966192) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 882783596854083598) (lf 106115288719529) (lf 106115288719529)) (lf 2056415) (lf 8523833459)) (node (node (lf 97318121824421) (lf 105564793733166) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695665) (lf 9445561718239270469668) (lf 141300197695665) (lf 141300197695665)) (lf 15906676901) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3244397) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 1098994318561935396) (lf 11879702695) (lf 11879702695)) (node (lf 15906513101) (lf 1062946276330930224) (lf 15906513101) (lf 15906513101)) (lf 110620845065368920025317422)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (node (lf 7852154917) (lf 8707601867903835865096) (lf 7852154917) (lf 7852154917)) (node (lf 9003002017000365523092) (lf 9445795929609149972560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8892402629997261095088)) (node (node (lf 6510092319) (lf 112160387203096) (lf 6510092319) (lf 6510092319)) (node (lf 16845856939) (lf 792714902304587796) (lf 16845856939) (lf 16845856939)) (lf 14832804045) (lf 17114816759)) (node (node (lf 101716705222793) (lf 8265060179407863906358) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026937276964839556) (lf 9445795905419894161444) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257831) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781442908838841073806) (lf 1044951123436044330) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 9445561725935851864114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8855513644349823500462)) (node (node (lf 3691241495) (lf 1490998) (lf 3691241495) (lf 3691241495)) (node (lf 31339772698647) (lf 828737102253850632) (lf 31339772698647) (lf 31339772698647)) (lf 2023647) (lf 7852564565)) (node (node (lf 10847144912193109417990) (lf 131951999451166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953444511) (lf 6494001601647080685604) (lf 12953444511) (lf 12953444511)) (lf 1013431976714764496) (lf 141304358904001)) (node (node (lf 102816082665643) (lf 112163071557696) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 1071947978161750054) (lf 57730333745221) (lf 57730333745221)) (lf 132506789159081) (lf 3375425)))) (node (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865974057410602) (lf 131956428636256) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 119311039013001) (lf 9445561721537805353002) (lf 119311039013001) (lf 119311039013001)) (lf 15772246187)) (node (node (lf 13624500363) (lf 112160387203096) (lf 13624500363) (lf 13624500363)) (node (lf 106114751783081) (lf 1098994319904112696) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085573321) (lf 9003056044246666379320) (lf 123709085573321) (lf 123709085573321)) (lf 62129722499121)) (node (node (lf 101715094446217) (lf 123158993305676) (lf 101715094446217) (lf 101715094446217)) (node (lf 466999) (lf 747675607495917582) (lf 466999) (lf 466999)) (lf 14564270233) (lf 7986815033)) (node (node (lf 57728185999399) (lf 139649252048936) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738222010417) (lf 9002803831672416895012) (lf 35738222010417) (lf 35738222010417)) (lf 7852630117) (lf 3211535))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1004393987374891044) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053955576194228362) (lf 9445795908718429044778) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8855504637150434525356)) (node (node (lf 113811198697611) (lf 94569274638376) (lf 113811198697611) (lf 113811198697611)) (node (lf 133053390700723) (lf 140752454680636) (lf 133053390700723) (lf 133053390700723)) (node (lf 1744981) (lf 1153035862406725692) (lf 1744981) (lf 1744981)) (lf 141303419347177)) (node (node (lf 10671579275) (lf 9371657641756916432920) (lf 10671579275) (lf 10671579275)) (node (lf 105565532897448) (lf 1071934784022216718) (lf 105565532897448) (lf 105565532897448)) (lf 1728667) (lf 17114816699)) (node (node (lf 101716705222823) (lf 116559910174766) (lf 101716705222823) (lf 101716705222823)) (node (lf 11953940561512800755716) (lf 1062939679261163556) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9003074085041038983332) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 16040468655) (lf 950352991003951142) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132676) (lf 9002893910262034235440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735787)) (node (node (lf 5704425491) (lf 1409068) (lf 5704425491) (lf 5704425491)) (node (lf 7852236857) (lf 6789149491433807593480) (lf 7852236857) (lf 7852236857)) (node (lf 974919) (lf 9003083092232709718120) (lf 974919) (lf 974919)) (lf 1990771)) (node (node (lf 125905692598437) (lf 123155503644696) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575931) (lf 9002812830075578630164) (lf 4362575931) (lf 4362575931)) (lf 778319) (lf 2105473)) (node (node (lf 6789194545579406164104) (lf 123157516910646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893181639) (lf 9002776811174164250662) (lf 13893181639) (lf 13893181639)) (lf 9076870068535266164902) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 1153044111562899498) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092016033906830) (lf 1153019369732145202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 12282175639) (lf 131953878499386) (lf 12282175639) (lf 12282175639)) (node (lf 11437512781245968695318) (lf 882780298319200264) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 2023575) (lf 16443654356)) (node (node (lf 127004935774343) (lf 95668786282536) (lf 127004935774343) (lf 127004935774343)) (node (lf 12550856863) (lf 9445480653445977653284) (lf 12550856863) (lf 12550856863)) (lf 843877) (lf 141304291655872)) (node (node (lf 837765199746654346) (lf 123158187999296) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99135164195684672269221896) (lf 8781713119864653971494) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1049465172316979368) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8855355999663247949896) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 8560081977201117233194) (lf 110514274869385) (lf 110514274869385)) (lf 7315742763)) (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446957) (lf 1062972119417978928) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 9445831941913494585394) (lf 53331750412361) (lf 53331750412361)) (lf 70926084202601)) (node (node (lf 12282159239) (lf 113262583201856) (lf 12282159239) (lf 12282159239)) (node (lf 16577405111) (lf 1098953083654209544) (lf 16577405111) (lf 16577405111)) (lf 729173) (lf 974903)) (node (node (lf 1035927981128999046) (lf 7527172394363048755240) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12282355871) (lf 8560054952304818077732) (lf 12282355871) (lf 12282355871)) (lf 1925349) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 116007604027400) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 1071950177185005610) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429734148749317144620)) (node (node (lf 1679533) (lf 92369580261406) (lf 1679533) (lf 1679533)) (node (lf 132504104607917) (lf 127558314950716) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 9445831945212029468728) (lf 132506252353741) (lf 132506252353741)) (lf 111225898279995991730552880)) (node (node (lf 972861642219094152) (lf 131955220676686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655833) (lf 9002776797980024717326) (lf 3825655833) (lf 3825655833)) (lf 1007643) (lf 13872528069060857757784)) (node (node (lf 31338833158153) (lf 102266124582956) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862534705) (lf 9002812838871671652388) (lf 70922862534705) (lf 70922862534705)) (lf 6778560549) (lf 3375385))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 1004400584444756004) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 8560118009296671146032) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574799)) (node (node (lf 927828394254614662) (lf 113260972589096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825623077) (lf 6789041405042750504968) (lf 3825623077) (lf 3825623077)) (node (lf 102762974708232082422267924) (lf 1071986461069115452) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507057660081)) (node (node (lf 1302559) (lf 95667712540696) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 6567779561946705330196) (lf 1531963) (lf 1531963)) (lf 1810525) (lf 14093889002893577470046)) (node (node (lf 128104447402121) (lf 7822257256844736544822) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377215173) (lf 9445669804630327558180) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535) (lf 3195179))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452175) (lf 950356289807319082) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644900102929465358) (lf 9003074054247129382960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735759)) (node (node (lf 10268876933) (lf 123156980039726) (lf 10268876933) (lf 10268876933)) (node (lf 7852236837) (lf 765686707470549000) (lf 7852236837) (lf 7852236837)) (node (lf 1777863) (lf 9445831974898843418734) (lf 1777863) (lf 1777863)) (lf 16846348531)) (node (node (lf 125355869642884) (lf 100066161770526) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953542839) (lf 936830091722719252) (lf 12953542839) (lf 12953542839)) (lf 2089183) (lf 70927023743041)) (node (node (lf 8560118009301034107016) (lf 109963645616186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 828753594928267302) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 139651399532616) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 9445525692740786323498) (lf 119311039013061) (lf 119311039013061)) (lf 16846266603)) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126824) (lf 122607492366386) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843418185) (lf 1062950674377441336) (lf 62127843418185) (lf 62127843418185)) (lf 70926084202545)) (node (node (lf 3825410069) (lf 112163608428616) (lf 3825410069) (lf 3825410069)) (node (lf 16577388723) (lf 9445777875628221857800) (lf 16577388723) (lf 16577388723)) (lf 729161) (lf 17114783987)) (node (node (lf 31338833174565) (lf 112161460944936) (lf 31338833174565) (lf 31338833174565)) (node (lf 864793395251757214) (lf 9445498667844487168036) (lf 864793395251757214) (lf 864793395251757214)) (lf 1990891) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 950349690858405902) (lf 15906250925) (lf 15906250925)) (node (lf 5302231115) (lf 8707800044979138199594) (lf 5302231115) (lf 5302231115)) (lf 132507057873101)) (node (node (lf 43432789794827) (lf 109961766567966) (lf 43432789794827) (lf 43432789794827)) (node (lf 1080969475564880044) (lf 129757338239036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670284) (lf 1071964470836232252) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192107185)) (node (node (lf 972878684850651272) (lf 131956428636256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543145) (lf 9002812826777043746830) (lf 4362543145) (lf 4362543145)) (lf 2056413) (lf 13872528069060052320312)) (node (node (lf 57728186064937) (lf 131952938975276) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953526449) (lf 8707691955289546227748) (lf 12953526449) (lf 12953526449)) (lf 15638241445) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 11879702699) (lf 1044957720103157796) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 882802288551755824) (lf 121510062301381) (lf 121510062301381)) (lf 69826438094895)) (node (node (lf 7600842271574514024582) (lf 139649252048936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094058517) (lf 6493992579054663139336) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406084) (lf 1153052355081388092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419117745)) (node (node (lf 999886538786652302) (lf 7379562404179991855128) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12550824107) (lf 9445471637450629873684) (lf 12550824107) (lf 12550824107)) (lf 15101305045) (lf 17249067259)) (node (node (lf 101716168319113) (lf 105565330604086) (lf 101716168319113) (lf 101716168319113)) (node (lf 954875284611965060) (lf 9445777891021384646692) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040927463) (lf 3391789))) (node (node (node (lf 9740205152083657170948) (lf 3375481) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040452263) (lf 116009885728810) (lf 16040452263) (lf 16040452263)) (node (lf 131405666967695) (lf 8560118010396182773810) (lf 131405666967695) (lf 131405666967695)) (lf 140203773255855)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 11363716797751540088852) (lf 8707655911099364409352) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 2023635) (lf 2007157)) (node (node (lf 10847144912193109426215) (lf 112160789856286) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953510063) (lf 1153002877057728532) (lf 12953510063) (lf 12953510063)) (lf 106390194929471084095537232) (lf 8657838145)) (node (node (lf 10994736881380318609451) (lf 131953878499386) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 57729259986953) (lf 936839987327369254) (lf 57729259986953) (lf 57729259986953)) (lf 132506789388489) (lf 3244349)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 123159530176596) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 8560118005998136262698) (lf 119310502109321) (lf 119310502109321)) (lf 16040943819)) (node (node (lf 11476787339) (lf 102264782405656) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526761) (lf 1044951124375568440) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858317001) (lf 9445615772429915291704) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695729)) (node (node (lf 84122774184073) (lf 1638472) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 738668408241160206) (lf 1515577) (lf 1515577)) (lf 14564368537) (lf 16577781943)) (node (node (lf 26940786663433) (lf 9371954888128416448552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019870683611294) (lf 8560081973902582349860) (lf 1144019870683611294) (lf 1144019870683611294)) (lf 7852597349) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 1062972117136277518) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 9445777894319919530026) (lf 13758980235) (lf 13758980235)) (lf 132507057627309)) (node (node (lf 9961593105864873598986) (lf 131951999451166) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 63225878470707) (lf 140746078969916) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745107) (lf 1062963868517138492) (lf 1745107) (lf 1745107)) (lf 141303419363537)) (node (node (lf 1269899) (lf 139654083887216) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 936826793187835918) (lf 106115288719513) (lf 106115288719513)) (lf 1826971) (lf 8523833403)) (node (node (lf 101716168335525) (lf 109962840309806) (lf 101716168335525) (lf 101716168335525)) (node (lf 140750441873584) (lf 882795691481989156) (lf 140750441873584) (lf 140750441873584)) (lf 16443547845) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3309933) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 1099000915631702052) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 1071953475719888944) (lf 14832738501) (lf 14832738501)) (lf 110621361578709332567638062)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 7852154901) (lf 8781388844198808289288) (lf 7852154901) (lf 7852154901)) (node (lf 778329) (lf 9445831958406169002064) (lf 778329) (lf 778329)) (lf 9445818464107209818288)) (node (node (lf 6510092313) (lf 113259898847256) (lf 6510092313) (lf 6510092313)) (node (lf 102816351084699) (lf 9002803822876323872788) (lf 102816351084699) (lf 102816351084699)) (lf 1810645) (lf 17114816751)) (node (node (lf 128105521225897) (lf 112162400469046) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 9445831934216913190948) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3244337))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 1062965521945559082) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 1062947375842558002) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372026984762365821102)) (node (node (lf 10268893331) (lf 139650191573046) (lf 10268893331) (lf 10268893331)) (node (lf 30239992635415) (lf 8560117987306438590472) (lf 30239992635415) (lf 30239992635415)) (lf 1826967) (lf 958549)) (node (node (lf 100617059377319) (lf 139648580960286) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114341551) (lf 747687702123823140) (lf 17114341551) (lf 17114341551)) (lf 1153045214564942040) (lf 141304358772929)) (node (node (lf 102815948431499) (lf 113262583201856) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 1098969576328626214) (lf 57729259970569) (lf 57729259970569)) (lf 1080992019110461640) (lf 3440961)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 9372026976508780085344) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 882798990016872490) (lf 128107132035209) (lf 128107132035209)) (lf 9224444023324234301610)) (node (node (lf 1417355) (lf 113259898847256) (lf 1417355) (lf 1417355)) (node (lf 132503030849705) (lf 116011630624828) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595529) (lf 9445777902016500924472) (lf 132505178595529) (lf 132505178595529)) (lf 70926084153393)) (node (node (lf 119307280490633) (lf 131955086458956) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 8707610878401625505806) (lf 35737953558553) (lf 35737953558553)) (lf 778333) (lf 8658002025)) (node (node (lf 57727112241161) (lf 7379481350381815316524) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575929) (lf 9445525689442251440164) (lf 4362575929) (lf 4362575929)) (lf 7315693637) (lf 3244303))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 950352990869733412) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 9445831937515448074282) (lf 1679437) (lf 1679437)) (lf 1080994218401956012)) (node (node (lf 96217938911367) (lf 95668786282536) (lf 96217938911367) (lf 96217938911367)) (node (lf 133053122240658) (lf 1099005866588143720) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327135043605) (lf 1062977062656868412) (lf 64327135043605) (lf 64327135043605)) (lf 132507057856721)) (node (node (lf 12550660251) (lf 6715371531134182948888) (lf 12550660251) (lf 12550660251)) (node (lf 105565532897432) (lf 1098956382189092878) (lf 105565532897432) (lf 105565532897432)) (lf 2056395) (lf 16846315707)) (node (node (lf 97318121824393) (lf 123156980039726) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910847266820) (lf 1071946878650122276) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892455) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 1004403883113906214) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 8707908134668730171440) (lf 1695823) (lf 1695823)) (lf 132507192090831)) (node (node (lf 5704458261) (lf 102266258800686) (lf 5704458261) (lf 5704458261)) (node (lf 3825508373) (lf 747672308961034248) (lf 3825508373) (lf 3825508373)) (node (lf 974871) (lf 9445831971600308535400) (lf 974871) (lf 974871)) (lf 111830139851395719213236274)) (node (node (lf 94569275629700) (lf 131951596797976) (lf 94569275629700) (lf 94569275629700)) (node (lf 35738222026797) (lf 9445534687845413175316) (lf 35738222026797) (lf 35738222026797)) (lf 1040479) (lf 8658083953)) (node (node (lf 8560118009301034123428) (lf 9371954895824997842998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503794375) (lf 792724797909237798) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3359031))) (node (node (node (lf 756688309476966532) (lf 3219847) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688745) (lf 950360688256548912) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 9002893911361545863218) (lf 1712209) (lf 1712209)) (lf 62129856946281)) (node (node (lf 10671546515) (lf 1523770) (lf 10671546515) (lf 10671546515)) (node (lf 11437512781245968597014) (lf 936823494652952584) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 9076798002143725928598) (lf 134706416615636)) (node (node (lf 100617059360903) (lf 7084369471799921393704) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114292407) (lf 6494019616045590200356) (lf 17114292407) (lf 17114292407)) (lf 876645) (lf 1157564758318907584)) (node (node (lf 1053944579064430763) (lf 9371954901322555981888) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99135754527527676485877768) (lf 9445831935316424818726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080992019110232232) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 112163608428616) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 8707655929791062081578) (lf 128107132035271) (lf 128107132035271)) (lf 7449960491)) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 1098994319367241776) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 882806686598266936) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913489)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 1152996279987961864) (lf 101717107859607) (lf 101717107859607)) (lf 5973385241) (lf 8523800691)) (node (node (lf 1035927981531652230) (lf 109962437656616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17114259631) (lf 8707628904894762926116) (lf 17114259631) (lf 17114259631)) (lf 1990885) (lf 3252619))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 122604673794056) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 1098971775351881770) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 110016382146554406048989228)) (node (node (lf 112161729888388) (lf 95668115193886) (lf 112161729888388) (lf 112161729888388)) (node (lf 132504104607913) (lf 129749620514876) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 936856480001851452) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 972878684850667668) (lf 1687630) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532537) (lf 792711603769704462) (lf 532537) (lf 532537)) (lf 104576584825608356753915930) (lf 13872528069060857757752)) (node (node (lf 57728185999397) (lf 109962706092076) (lf 57728185999397) (lf 57728185999397)) (node (lf 8657575993) (lf 9445534696641506197540) (lf 8657575993) (lf 8657575993)) (lf 15906709733) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 1004403882979688484) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 8707691961886615994416) (lf 14027432139) (lf 14027432139)) (lf 69826572574767)) (node (node (lf 927837190347636870) (lf 123156577386536) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3825623061) (lf 639585917903945736) (lf 3825623061) (lf 3825623061)) (node (lf 134704738771093) (lf 1099008059235991612) (lf 134704738771093) (lf 134704738771093)) (lf 141303419314385)) (node (node (lf 10551960965571011592206) (lf 100065759117336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11584825526706189451290) (lf 6789140490831622602772) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510321749) (lf 14093889002893577404510)) (node (node (lf 101716705222821) (lf 8264979114614571089974) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111478853765) (lf 8707908128071660404772) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719) (lf 3244331))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040452267) (lf 1004399485335765034) (lf 16040452267) (lf 16040452267)) (node (lf 114912858300615) (lf 9445795912016963928112) (lf 114912858300615) (lf 114912858300615)) (lf 140203907735727)) (node (node (lf 14295441557) (lf 131953073193006) (lf 14295441557) (lf 14295441557)) (node (lf 7852236821) (lf 8707628889501600137224) (lf 7852236821) (lf 7852236821)) (lf 2023641) (lf 16577880243)) (node (node (lf 1368103) (lf 102265185058846) (lf 1368103) (lf 1368103)) (node (lf 12953542831) (lf 1062930883168141332) (lf 12953542831) (lf 12953542831)) (lf 1826975) (lf 70927023611969)) (node (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 8560118003799113007142) (lf 57729259987013) (lf 57729259987013)) (lf 132506789404873) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 123158993305676) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 801734196187250730) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091)) (node (node (lf 1400971) (lf 86871619387416) (lf 1400971) (lf 1400971)) (node (lf 11216124835161333678124) (lf 1098976173398679602) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192781) (lf 1071957873766400056) (lf 62128917192781) (lf 62128917192781)) (lf 62129856716849)) (node (node (lf 31337759285257) (lf 113263120072776) (lf 31337759285257) (lf 31337759285257)) (node (lf 12282290327) (lf 9445831918823750402056) (lf 12282290327) (lf 12282290327)) (lf 729113) (lf 16577880247)) (node (node (lf 22542605918217) (lf 113260972589096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1144019870952112302) (lf 6789194542823244169252) (lf 1144019870952112302) (lf 1144019870952112302)) (lf 133056612319460) (lf 3178761))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 15906218149) (lf 1004392886386851854) (lf 15906218149) (lf 15906218149)) (node (lf 5167996939) (lf 9445669807928862441514) (lf 5167996939) (lf 5167996939)) (lf 132507057873069)) (node (node (lf 43433863667727) (lf 112160789856286) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080969475564880040) (lf 130856044576828) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898670280) (lf 1098986069003108412) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419363561)) (node (node (lf 3959676955) (lf 1835104) (lf 3959676955) (lf 3959676955)) (node (lf 4362543129) (lf 828740400788733966) (lf 4362543129) (lf 4362543129)) (lf 1810587) (lf 13872528067960540692536)) (node (node (lf 57727649128457) (lf 139649520484396) (lf 57727649128457) (lf 57727649128457)) (node (lf 17248559289) (lf 8781478931584518651940) (lf 17248559289) (lf 17248559289)) (lf 16443613413) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510351) (lf 1062965521542905892) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432133) (lf 936845484885508144) (lf 14027432133) (lf 14027432133)) (lf 110621361578709332567834702)) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 7852236851) (lf 738665109706276872) (lf 7852236851) (lf 7852236851)) (node (lf 8117540287063797563540) (lf 1153055653616320572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107210014928)) (node (node (lf 4362330137) (lf 7822320290746845429784) (lf 4362330137) (lf 4362330137)) (node (lf 16845856947) (lf 6494019607249497178132) (lf 16845856947) (lf 16845856947)) (lf 15101305037) (lf 17249067255)) (node (node (lf 128105521160357) (lf 9371810780636921724982) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026932878649892996) (lf 8781713118765142343716) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577798375) (lf 3457327))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 122606955495466) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 8781478939281100046386) (lf 113813078204559) (lf 113813078204559)) (lf 9372026984762366017742)) (node (node (lf 2080579607) (lf 123157516910646) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 9002803816279254106120) (lf 1499191) (lf 1499191)) (lf 1728663) (lf 7852679253)) (node (node (lf 10847144907794660253702) (lf 116558836432926) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953510047) (lf 9445669795834234535956) (lf 12953510047) (lf 12953510047)) (lf 141302345441489) (lf 70926084087873)) (node (node (lf 10994736874783114616842) (lf 139650460008506) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729796874309) (lf 1044926379994873894) (lf 57729796874309) (lf 57729796874309)) (lf 132506789388457) (lf 3277117)))) (node (node (node (node (lf 80273610948740) (lf 3457359) (lf 80273610948740) (lf 80273610948740)) (node (lf 59927477755949) (lf 131955623329876) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595131529) (lf 8707691958588081111082) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787)) (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (node (lf 106114751783085) (lf 1044957721445335096) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 9445669815625443835960) (lf 123709085573325) (lf 123709085573325)) (lf 70926084186193)) (node (node (lf 101715094462613) (lf 139651399532616) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543159) (lf 8707601871202370748430) (lf 4362543159) (lf 4362543159)) (lf 15101272265) (lf 1144050111280365750)) (node (node (lf 57727649128487) (lf 131952670539816) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144016572148727966) (lf 8707655926492527198244) (lf 1144016572148727966) (lf 1144016572148727966)) (lf 7047258181) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 950352989795991572) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772278987) (lf 8781713122063677227050) (lf 15772278987) (lf 15772278987)) (lf 1080994218402152652)) (node (node (lf 9961593105864873598982) (lf 1294366) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 133603213631667) (lf 140751649374268) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 1071971067906097212) (lf 1990867) (lf 1990867)) (lf 141303419363505)) (node (node (lf 1532059) (lf 2080894) (lf 1532059) (lf 1532059)) (node (lf 101717107875993) (lf 1044913185855340558) (lf 101717107875993) (lf 101717107875993)) (lf 1728715) (lf 17114816755)) (node (node (lf 92919941079177) (lf 8265060175009817395246) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 936838887815741476) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 1153037514090479652) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 1098975073886765104) (lf 15906480325) (lf 15906480325)) (lf 110621361578709332299202606)) (node (node (lf 7748434236364146507923) (lf 113261241024556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107685) (lf 9445471630853560107016) (lf 4094107685) (lf 4094107685)) (node (lf 729159) (lf 9003074085033454960744) (lf 729159) (lf 729159)) (lf 9445818464106941382832)) (node (node (lf 3020234789) (lf 8265096191712208519192) (lf 3020234789) (lf 3020234789)) (node (lf 138001260109995) (lf 6789203541226405904404) (lf 138001260109995) (lf 138001260109995)) (lf 1810637) (lf 17114783983)) (node (node (lf 128104984289417) (lf 113261912113206) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302198343) (lf 6494019617145101828134) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3260721))) (node (node (node (lf 110511187370117) (lf 3506553) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622125) (lf 1062972119015325738) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297806) (lf 1071954575231516722) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372026984762097385646)) (node (node (lf 10671562903) (lf 109963645616186) (lf 10671562903) (lf 10671562903)) (node (lf 11437233557518980268054) (lf 8781478916191355863048) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 2023623) (lf 134706416615636)) (node (node (lf 96218610196615) (lf 7600842277067709333544) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114341535) (lf 8560036937906308562980) (lf 17114341535) (lf 17114341535)) (lf 1153045214564942032) (lf 141303419248833)) (node (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 1153012772662378534) (lf 57729796874249) (lf 57729796874249)) (lf 1080992019110461608) (lf 3506497)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 11879686315) (lf 139653010145376) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906121) (lf 936842186350624810) (lf 128107668906121) (lf 128107668906121)) (lf 1941613)) (node (node (lf 1679499) (lf 123155503644696) (lf 1679499) (lf 1679499)) (node (lf 132504104607919) (lf 122608700391484) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 8781713129760258621496) (lf 132506252353743) (lf 132506252353743)) (lf 62129454063665)) (node (node (lf 119309428007061) (lf 1671244) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543159) (lf 9002758783581515202574) (lf 4362543159) (lf 4362543159)) (lf 1007709) (lf 8658001977)) (node (node (lf 31339370061861) (lf 7527055302971760164908) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362575921) (lf 6789203550022498926628) (lf 4362575921) (lf 4362575921)) (lf 7315693605) (lf 3293455))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 1004396186398179364) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 801737494722134064) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 113810124955783) (lf 105564391079976) (lf 113810124955783) (lf 113810124955783)) (node (lf 133053390676114) (lf 1099008065611399276) (lf 133053390676114) (lf 133053390676114)) (node (lf 102762974726248130400632900) (lf 1071984262045827132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057856689)) (node (node (lf 1269909) (lf 7084306412609045069848) (lf 1269909) (lf 1269909)) (node (lf 101717040758936) (lf 1152999578522845198) (lf 101717040758936) (lf 101717040758936)) (lf 1663131) (lf 16846250171)) (node (node (lf 128104984289447) (lf 9371954891426951331886) (lf 128104984289447) (lf 128104984289447)) (node (lf 11953940565911115702276) (lf 1098968476816998436) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7449944167) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 116009617293350) (lf 11745452199) (lf 11745452199)) (node (lf 61028331806735) (lf 8781695110963702595632) (lf 61028331806735) (lf 61028331806735)) (lf 140203907735783)) (node (node (lf 5704425477) (lf 105564793733166) (lf 5704425477) (lf 5704425477)) (node (lf 7852204069) (lf 8560036922513145774088) (lf 7852204069) (lf 7852204069)) (node (lf 103367511432038938879508502) (lf 9003083094431732973676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577896691)) (node (node (lf 125355869667493) (lf 139648178307096) (lf 125355869667493) (lf 125355869667493)) (node (lf 4094124077) (lf 828743699323617300) (lf 4094124077) (lf 4094124077)) (lf 778271) (lf 8658083937)) (node (node (lf 8560081976655523119240) (lf 131953610063926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13490512007) (lf 8560081975002093977638) (lf 13490512007) (lf 13490512007)) (lf 7584161865) (lf 3408183))) (node (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446959) (lf 116010288382000) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 9003056040948131495986) (lf 44535523156041) (lf 44535523156041)) (lf 70926084202605)) (node (node (lf 12282159251) (lf 139650460008506) (lf 12282159251) (lf 12282159251)) (node (lf 12416639155) (lf 1044909887320457224) (lf 12416639155) (lf 12416639155)) (lf 1777753) (lf 134706416615636)) (node (node (lf 819750800968704134) (lf 7084387486198430908456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12550791327) (lf 6789167521225479897124) (lf 12550791327) (lf 12550791327)) (lf 876647) (lf 141303352131776)) (node (node (lf 1053937981860438154) (lf 131954281152576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99135754527527676485861384) (lf 6789194546121779052586) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080992018976014504) (lf 3195205))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375433) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 33538393350187) (lf 116561655005256) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614601) (lf 8781442906086034505770) (lf 114912455614601) (lf 114912455614601)) (lf 7181262891)) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 11215908654132681343016) (lf 1153037514895786032) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62128917192783) (lf 936849882932019256) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913457)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 8781695088973470040072) (lf 135802102669479) (lf 135802102669479)) (lf 6510288969) (lf 7986896951)) (node (node (lf 1384489) (lf 8265060171711282511912) (lf 1384489) (lf 1384489)) (node (lf 17114259615) (lf 8781415881189735350308) (lf 17114259615) (lf 17114259615)) (lf 1925351) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 882780299325898760) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 1153014971685634090) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429720636300764741676)) (node (node (lf 1171471) (lf 102265185058846) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 129756532932668) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1008921229322191048) (lf 1044942872669356092) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419363565)) (node (node (lf 7969822186296669536392) (lf 131955623329876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 466985) (lf 9002803819577788989454) (lf 466985) (lf 466985)) (lf 1810643) (lf 13872528069060857626680)) (node (node (lf 57727112224777) (lf 113261241024556) (lf 57727112224777) (lf 57727112224777)) (node (lf 8657575985) (lf 828752495416639524) (lf 8657575985) (lf 8657575985)) (lf 16443580645) (lf 3522841))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 11142328842871013457934) (lf 116009483075620) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 13758980293) (lf 9002839867066505691184) (lf 13758980293) (lf 13758980293)) (lf 62129856700463)) (node (node (lf 927837191354310794) (lf 131952670539816) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7852204083) (lf 6125057697579801018376) (lf 7852204083) (lf 7852204083)) (node (lf 134705007206597) (lf 1153051255569743932) (lf 134705007206597) (lf 134705007206597)) (lf 141303419314353)) (node (node (lf 10671579279) (lf 9371765728147973521432) (lf 10671579279) (lf 10671579279)) (node (lf 11585104750433446281258) (lf 738671706776043540) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 6510321741) (lf 14093889002893308969054)) (node (node (lf 97318121808009) (lf 102266795671606) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 8781695104366632828964) (lf 125908377247941) (lf 125908377247941)) (lf 7986798631) (lf 3309867))) (node (node (node (lf 79791760605869319544422404) (lf 3391859) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 950357389318963242) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 9445831940813982957616) (lf 131405666967755) (lf 131405666967755)) (lf 132507191861423)) (node (node (lf 14295408773) (lf 1425454) (lf 14295408773) (lf 14295408773)) (node (lf 7852040213) (lf 792708305234821128) (lf 7852040213) (lf 7852040213)) (lf 1777815) (lf 16846315699)) (node (node (lf 30239724216359) (lf 8855337962174994251806) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953542815) (lf 1071938082557100052) (lf 12953542815) (lf 12953542815)) (lf 1843297) (lf 8657969249)) (node (node (lf 32438747504683) (lf 116560715481146) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 9445561719338782097446) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404841) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 139651667968076) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455598217) (lf 9002812842170206535722) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059)) (node (node (lf 1663115) (lf 92369177608216) (lf 1663115) (lf 1663115)) (node (lf 11216124835161333678120) (lf 1099000916571226162) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192777) (lf 1098979471933276216) (lf 62128917192777) (lf 62128917192777)) (lf 70926084186217)) (node (node (lf 3825410057) (lf 123158724870216) (lf 3825410057) (lf 3825410057)) (node (lf 16577388711) (lf 666610814203101198) (lf 16577388711) (lf 16577388711)) (lf 15101272277) (lf 17114783975)) (node (node (lf 57727112241189) (lf 116559507521576) (lf 57727112241189) (lf 57727112241189)) (node (lf 1144019870952112286) (lf 792723698397610020) (lf 1144019870952112286) (lf 1144019870952112286)) (lf 1876069) (lf 3211529))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 950352989393338382) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893214411) (lf 8707908131370195288106) (lf 13893214411) (lf 13893214411)) (lf 132507057823949)) (node (node (lf 9961448981879698046982) (lf 113260301500446) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1080969475564863656) (lf 134154579509308) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898653896) (lf 1153029265336860732) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507192074449)) (node (node (lf 1302683) (lf 139653010145376) (lf 1302683) (lf 1302683)) (node (lf 3825541145) (lf 9445561706144642564110) (lf 3825541145) (lf 3825541145)) (lf 1827019) (lf 2056315)) (node (node (lf 57728185999369) (lf 100067235512366) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559281) (lf 9002839860469435924516) (lf 17248559281) (lf 17248559281)) (lf 15906676933) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3195245) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221931) (lf 1062972118612672548) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832771277) (lf 1044931877553012784) (lf 14832771277) (lf 14832771277)) (lf 110621361578709332567834670)) (node (node (lf 82814444134824463330082835) (lf 105564659515436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3422855189) (lf 8560027915313891016712) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406036) (lf 9445831951809099235396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464107210014896)) (node (node (lf 6509813785) (lf 109961363914776) (lf 6509813785) (lf 6509813785)) (node (lf 12550758555) (lf 765693304540315668) (lf 12550758555) (lf 12550758555)) (lf 1843421) (lf 17249067247)) (node (node (lf 128104447385737) (lf 109963377180726) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026937276696404100) (lf 9003074047650059616292) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257863) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452239) (lf 950367284923760682) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717199) (lf 9002839868166017318962) (lf 131405532717199) (lf 131405532717199)) (lf 9372026984762366017710)) (node (node (lf 3691192343) (lf 131953610063926) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796967) (lf 9445525674049088651272) (lf 31339772796967) (lf 31339772796967)) (lf 1827015) (lf 7852679253)) (node (node (lf 10847144912192706764806) (lf 123155906297886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 17114341559) (lf 6272640672762163413028) (lf 17114341559) (lf 17114341559)) (lf 9445746397716005191888) (lf 141304358904033)) (node (node (lf 10994736881380318601226) (lf 109964048269376) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 44535120437257) (lf 1062940778772791334) (lf 44535120437257) (lf 44535120437257)) (lf 128108474212521) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3490127) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 139652204838996) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668971721) (lf 9002839863767970807850) (lf 128107668971721) (lf 128107668971721)) (lf 16846250155)) (node (node (lf 11476885643) (lf 109961363914776) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849709) (lf 1062965522885083192) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 8707908139066776682552) (lf 132505178595533) (lf 132505178595533)) (lf 70926084186161)) (node (node (lf 101715094462601) (lf 113263388508236) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655833) (lf 9002749776382260445198) (lf 3825655833) (lf 3825655833)) (lf 15101272217) (lf 8658018421)) (node (node (lf 31338833174537) (lf 9372026945722454507560) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 8781442902787499622436) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 950356288330924052) (lf 61026184060971) (lf 61026184060971)) (node (lf 13893197963) (lf 9003074050948594499626) (lf 13893197963) (lf 13893197963)) (lf 1080994218402152620)) (node (node (lf 113810124955787) (lf 139648580960286) (lf 113810124955787) (lf 113810124955787)) (node (lf 102266796662930) (lf 140746079068220) (lf 102266796662930) (lf 102266796662930)) (node (lf 1728659) (lf 1098992666072973372) (lf 1728659) (lf 1728659)) (lf 132507191877809)) (node (node (lf 10671579283) (lf 86871619387416) (lf 10671579283) (lf 10671579283)) (node (lf 106115288604825) (lf 1062927584633257998) (lf 106115288604825) (lf 106115288604825)) (lf 2056403) (lf 17114816747)) (node (node (lf 128104447402149) (lf 112161863598126) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 1044925280483246116) (lf 46734412161093) (lf 46734412161093)) (lf 15369543845) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3162479) (lf 13355835527) (lf 13355835527)) (node (lf 11879702671) (lf 1153044111160246308) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 1153018270220517424) (lf 15906611405) (lf 15906611405)) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 4094107669) (lf 6494001586253917896712) (lf 4094107669) (lf 4094107669)) (node (lf 974937) (lf 9445795942803289505896) (lf 974937) (lf 974937)) (lf 9445818463007429755056)) (node (node (lf 10773348923201055662084) (lf 116558433779736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1126002723126591642) (lf 801722101559345172) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 794719) (lf 9445881521099734106334)) (node (node (lf 128105521160329) (lf 116560447045686) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736546106405347334) (lf 765703200144965670) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15503777959) (lf 3326257))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695688749) (lf 1098994318964588586) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 1098976173398392882) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372022478413690945710)) (node (node (lf 10268893319) (lf 123157785346106) (lf 10268893319) (lf 10268893319)) (node (lf 11437512781245968695334) (lf 9445561702846107680776) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1630359) (lf 16443654372)) (node (node (lf 100616656707719) (lf 8855220874082240544808) (lf 100616656707719) (lf 100616656707719)) (node (lf 12550856879) (lf 8781397866791225835556) (lf 12550856879) (lf 12550856879)) (lf 1153045214564909264) (lf 141304291786944)) (node (node (lf 102816082649227) (lf 8855446067257749012544) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877828) (lf 8781695105466144456742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8855486620552901755048) (lf 3522881)))) (node (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 139654083887216) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 1044928579018129450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129722466349)) (node (node (lf 1417349) (lf 131951596797976) (lf 1417349) (lf 1417349)) (node (lf 106114751766697) (lf 116012436029500) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556937) (lf 9003074058645175894072) (lf 123709085556937) (lf 123709085556937)) (lf 70926083956785)) (node (node (lf 119309428007049) (lf 139651667968076) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772715033) (lf 765690006005432334) (lf 31339772715033) (lf 31339772715033)) (lf 761883) (lf 7852597305)) (node (node (lf 26940786647049) (lf 7822203208151649861676) (lf 26940786647049) (lf 26940786647049)) (node (lf 8657575997) (lf 801730897652367396) (lf 8657575997) (lf 8657575997)) (lf 7852564549) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 950356289404665892) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458500) (lf 9002812845468741419056) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1080994217999302828)) (node (node (lf 113811198697607) (lf 109962437656616) (lf 113811198697607) (lf 113811198697607)) (node (lf 1089973376620322962) (lf 1153051261139943532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 102762089264516544363790356) (lf 1099005860212703292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347153)) (node (node (lf 1810581) (lf 7822176175558769311768) (lf 1810581) (lf 1810581)) (node (lf 864792845495894168) (lf 8781713106670514438158) (lf 864792845495894168) (lf 864792845495894168)) (lf 2056347) (lf 1144052310303654074)) (node (node (lf 101716168335497) (lf 131953073193006) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 1153011673150750756) (lf 117111747322053) (lf 117111747322053)) (lf 7986815079) (lf 3326247))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 122606687060006) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 9003056039848619868208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192058063)) (node (node (lf 10268876947) (lf 109962840309806) (lf 10268876947) (lf 10268876947)) (node (lf 7852204053) (lf 8781397851398063046664) (lf 7852204053) (lf 7852204053)) (node (lf 1777875) (lf 9445804952201567518828) (lf 1777875) (lf 1777875)) (lf 16846332147)) (node (node (lf 1026915284316102788) (lf 7379454321087469649950) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362575917) (lf 9002839851673342902292) (lf 4362575917) (lf 4362575917)) (lf 1843423) (lf 8658083905)) (node (node (lf 8560118005452542083208) (lf 9372026953419035902006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503843527) (lf 9002803832771928522790) (lf 15503843527) (lf 15503843527)) (lf 7584161833) (lf 3424567))) (node (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 122607358148656) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 9445777898717966041138) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946257)) (node (node (lf 10671546503) (lf 109964048269376) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957927) (lf 1062924286098374664) (lf 101717107957927) (lf 101717107957927)) (lf 6510288981) (lf 16443539668)) (node (node (lf 1035927981531660455) (lf 8855301938875533361192) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 17114292399) (lf 765702100633337892) (lf 17114292399) (lf 17114292399)) (lf 1594336947366314084) (lf 3162371)) (node (node (lf 1053944578930204810) (lf 9372026958916594040896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912455614661) (lf 792726996932493354) (lf 114912455614661) (lf 114912455614661)) (lf 1925227) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p29706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c2b94e47835e2b52722c121024603e419c4e1f87b2387a721c4f702453906720887295bf157c28b857295a72c1c569818f15bd2046440881090c30a1446b46a38ab61c0432286a30e8e383c43043bf89660efa6fbc4b31bed3906351886390ca218a17dc16705f538fe24d8cfe8f9b221c43287cc9c6f38dc3934e3d885e150271dc0e501f2144c0924e3988d6031a71bcd0710d938d619286f30e4d34fe2598d3e8fcf21f43f34e33804a02923edc8810fb5384e2a7812f0aca03d428b8d1b0ae60eb470981409c1b154c7064d958e4e36543ed4e319c1e21aa411c88110461372717c70b0e1e163269ec4b31a791fe62af84a50a2a15ba3fbc7f90fed38b6443881590ca2052677c703063233ba715c50b0bba1caa3a2c55b0e8938a625a85409c4f17442fb4e2599d20052267c4b3099d388e1718ba49c430be43efc8710fbd1fc63f8887e9c3f198c2384e1d8e6e1cd42c64e1b896a1cd437444cb8486314a1dfc3bf099538662d286369c2f12cc2654837907220da041c3dd09f5020604080090105385632c865d0b191d1632287449c2704a4044804b1c11380e2a781408fc71fe43f1481d9c062072708c60f03f9383e440887e9c1b03940a04e0b8ab61c243a14e0981c6037c00a4e0787b2109a174c2b105d138161fe8809903a21f44044e0390fa220a700c5cb0ead37fe07c81248f5720e43d54dfd906e20e443a47f191021fc231fc55f0c7d37ee01181569bf314442a984cc9bef15441df84cc9beb0234696c2611a5937ce03287b78f6e21e43c64df18bae175427d4def8c2a19ba6f6c6e10b1936762eb8d9c9bd7161c6f4c04f03011e9641c87a49bcf16942fa4de58b4e17d26f1c2030c6d37862c486f69bbf162c37b4da38c1e02346d14d799af21eba6e9c5d11ba5377604b85409bb7092c6ecc60f03f534de0468d369baf16142fa4dd58b1618da6e9c0550309374635e85a50ba206f42fa4dcf8c0a090c04381ec90bb094c2e881bd1af51fb642e87ec9b9b034c15b4dcb810e08fc0f644cf8a96133a6e2c0931b89372604680a49b8f1b8415d4801905e20026e2c24d03f9370e6b987ac9b8316142c5863c9b7f112422b85409b7b16b437b4dbb8b4e1bda6dcc4470a8136de30186269b6b0eac12b82ac9b6708740ff4db18cf636926d7c3dd002936b625d83ba9b57004415d4da98b0e162c0c28011057d369e0078013030a162415f4da58c02188a6d1c22503fd357e2d38d5e9b43144427d4d9f8b4e17da6cec05b0305344601a8d109b3702240604d998fa6211e43488469b2f16ac6a84d95910221aa6c9c7c50f0a33726c8c58b0cdd1dfe3bf80069b1f097c02a81fd0b0e06126bfc5cb0d5a35fa6b4c6150126099c6b44149829203026c6c6170a81362e43488509b13080c6a84d8788aa0f426c2c59f09760ef23d3c2fd06711e2e3c587a69b0716ac0b04d8180b613ea6bfc74f0cdd35f66bc884e9af701540c04d7990f61f426bbc17d02fe003c2c382009aeb16d40ae485581a634e23c3c78710a935ce43c87b69ae308846ab4d6f8406355a6b6c0370b6e05826b5c5b5005e05823ddc5cb0be91e163c287ba908315fc3c388409ad308840fe41eb8c0607aa6b3c6351acb182c30685408f831edc43c87ce8f031f043c08d638f9e0a2a6b0c5b50dc2058c00682ba9abf1b8437b47c390f61f0a6acc1b11ab1350e0d882491aba057c2c085831a853576004800b0302356e2c381fc9ab3089c6abc02f02b535562da8d509aa716d41138d51805e058a6a7c2570555353601b85b70799352e01b85b7079d35262d5815c9a8f21e43e04d458a2604a26a1c181001e07f26a0c519084d34fe2888d3d8aa6133a69dc8690ffd34e637082bc9a6f092c0fc4d35806e16dc0af4d3390a21ec643487b09a63186404c81fe9a5f183c31e483f8f0a20fc2bf4d2d8c2a07f2695c6251a531f0443c884c9a4f0adc15c800d0b0a058a31fc54b0a1e15c231dc63b0b0618fa66ec043047e05b23d4c8810f5103262e585f2818f031c00780c8890b3374242848b08fa248a66ec48512221204486432b86560c74196893a99b3337466c4d25826204d415e4cdd99ba335433e8cda99b3337466c4485922e246c242890a99c700fc2e1816c99bb3374347867b19c5337666e868319c1348e27084df0266259e04c854092c31b844afc5a70de91fce43788710fe517f62fe895f0bbe259a405c865101517f62f085dd12c117ee2fe85810bf5348636582ac9a3f157c259850f09f534760ca8189159d346e097814a99ff158467f4d198c2a19c268bc34b057e162c1004d158c2e07f2371c08b011e13ec2a086e30b1a1cdc38a4d1386ae10a639e873b0b19108e21484e30845344626485b307a1343e2db81628c23184c30885409a1b04c409980149a1714640944d099066341e43e881c9a0b10ac21f4d03886e11e240bc56309f61d442a047898f12205a680c56107b210bc249847299ff0f6423b4cfd8abe127c2a6856e99f71ce437382bc8ceb185410046738cea161c3394cf98e220e42095c1f903fa04d430b86190a81048609584e7024133de301862299eb16f4302865099e709b40c24cf18b4e17ca677c2b105f133b607780db022133ae28683230e4d146e342867f1975134e25884d30a361302674c08b011e1502673c5830066058a672c0d30575) (ReplayFast.packedGroup 6 0xd843f687d503d207ac7798c3e83d71be41cb8a8f1de62cac11a8c0e83d31fa46a38203030e0b3416481e9036608b40ac858d0b761fac5a08b23164e2c7411981ea8fd71fb43ea87eb0f0a2ac46048cdd17bd2ac65478239046a2f62547c9c10eb60a220f4cb8917322c5c043823503d1290e09a802d01d2034c25b801306860e5c1ab8e4d0df2294c10180a303ea0884521854108722a3c1b087ed0faa320416682c917322ac45e74c818df20e5c7798c81187e2ac634b8290951f1be47798759198a315434b893512621d744968a8b893a15d2529c1fd0256339c521ca43156229241688a8a9487294c54782e31485294e16682c914a539361128e1098f70b24641488b83ea16323f1c7e3111521d62588503108227844ae89ed0e0603bc67582b11d4a21ac43a8a8d18f615142a488230f4a28745078ea31b160f9c50548418a061c0472687268fcf00b4074451f8eb2255c4ae8949128a1d743ad82b112b2256c63d85750ff2128c282c94f076e25421a4c0ef096214343ac83130eba1d6c28284c10986147c2a4834913d227ac4f28749894615d21a4c55b0e060c4c1588cef0fba1f843ed87df0fb21f9c36d87a110d6221463b82eb06921ca43a4835d0b4618142e0884b10821ed2282c55b0e0603bc258850d1036208468387db10461e2c43685050e520fac67789e913d61fe44f14ef38de624a2731c53f1cc53bbe4a2895d12921c0c28186f31ddd38864ab89d7142e279c07787031c960ac471088849de31f0c3e84eef9cba392a776c079066a03e468543c5878a039c6fc4eeb8f0e189243fc87f10613ba62e88184856b0ad437e4ee7801601f26c7c0931b1d3b9604681fc9dc7125c23a4ee1809e396a76fc3e50e5105ee0fb817b00293b7670e87569db717a42f7858c9db309543384ed7833e312276ac8030f693b4e28b8d049da316bc1e64ecf8e060c643944139827202dc0a54d058a9e3922407c5491a0a203c25e4805900a2212766c5a71bc233c2765c6df0ded3b2607b807e9d8f0c643934ec587b211c2761c06d01ee048a760c5df064e1cb275fc07902413af627284f902453aee01883ca9d7300c42d983ce99e701546794eb78aaa34340a04eb58b6e0f42759c0f51a353ac629381409d5f13e40944835902a20d2756c0f502513aae07b8e689d53013c0ed4ea786521c9a743c5811d0d38161db85491c0a12fa752ce3709813a8e077831702213a8601883cc9d3f02f468d4e9d8112029274dc8831d33341c2604e7d893639f274bc02b00f93a56025807c9ceb04d439c8e748107014c0414e9388b200c41e74e9199d20292747c4dd10160fea432c50f10c93a3621a865b08e13a2e30085910bc61894744c82d1089382e7058e3119d53a1e2c486f49013202425e4e858efe1eb2741ce2f0ead3a0601280a5001e01f273fc7330e021d743a1446f8c2211bc21c4e7d87b211ca230c3d508c139ee41288449cf316b431b4e778862150207ec10301f9342668484bc901f203c40f4d378a8a1bcc69b4e758eae119c2a04e538a920edc72984be8a4b14944444e7381f60052738c14b02760e32737c5b307991bfe21784708df31bfc2c286f89cab153c2b84e1f82ae35e41484db18b2e055a69bc56b1a12130268ec0fb01a9343e2e9818499db341c25f4ce38e661d0a440c5a907991c8e39184d907ed21f6215845e90f700d41e648798c8a1d1a438c3df1c3921be013802b099921a6081886780a213ea432c54b0add03f607e80148d471d6c3514861805e343a282c50519d9217e1728e5490af126c70f484f84fe2182425c5a31bf520f62c88db09077087469b483983263472417c19b19c5130e25884c288c3156423044c18962130225ec4b1097915ae2ab856a8e87156c3a141458aba05123a4c55b0e91117e2ac845e88c715642314525907214923d0c8390f41001e43480068f2321a43c8482590f620923fec87b0ff91ebe43d87ae905b21ec427480f90ca203a402c871100920ae438886e8db721f436d40cf90fa033a406c87d10191f6643e87d88f9721f43e547e591021f923f7c7ef10bd20a63f7884a90071fbc401479d905e1e723c9c82f0f2515fe43c857e87af21e41eb477f90f21dfa413c87910ad1e5e43c87968db7219c36d457f907615fa412c83d0afd1496416852489bb20a426e4805904e13723d0c82b09b91e0e41284dc87af20141eb40cf8f42033a003c783000d39b62e1816e9cd70d2c0fd858b03f2004c15e43bf8a2215441df47478ab61d1a675c70319d538062b18e009bf312cc6fc4d858042361268dc5651a35340e2b08d028dd312d437440d5896e03522bac55f0ae915c62af85708adf157c2b744d189661342266c4b3099911ce2b084728aef157c2bb44758ac211d2238c56108e111de2b0847688f3158423c47578ac61d5a0a5c5650295362e28a8d8a9c371c2c70d4d438436350a67ec51519f939a600a8e0901e6048a733c54f0ae7157c28a85729ccb153c2af8515094a15c2731c52b028139861ed84fa9cbf00440744e5d9c621c9a72dc02500f538063878e009cb313e40924e578ac20f6427d4e5585be0b9c5d34e51881213ea6c5c55f1ca11ffe6c587fe9ca720241fb4e518a9a127c2b847f38fe60ea2727c7f107511cae3958e4d90d621fe440855b10fe1d0a725c7331c1512fe25884be9c93)) (q (ReplayFast.packedGroup 6 0x31fa635ce2318fa1c746354e238e421c6c6374e218b620572679c5d319e537f62a5850f1c9137de2e687149a3b227c246889899c71c046714ceb8a8e12342b54c0d8a8e12242b54b2b817a02dc00a4b17894e2a3636b846b0d9d290e73d85e2942f00cc01b84cc93db154c70b49c78aa60442330c5e70cc21b524abc6f70b6613324a9c5f1084d250e6f88184927312b43ee84aa908310dc00a47dd8a2237da3eac511084d1ea62c385f28f4700b401884cc8f431dfc2d281dc8eff00bc58b45c1811203122acc49b0cc61b522abc58505710f9e2f183d790521ed206ec12f0aaa0502054c4e709ee1092022c84112a61bcc19b80a907ce0c4c022836706d2037406d814f12ae25ca06ec04506d2254c379833701520f9c420833106261f5406e872f128a0c4c393886b0fb60da41b383ad07ae24e407886f905f20b2c66643d786261c9c4358e0f0f520d941b383ab075a1d1c3a185230df224dc4a18c6701e208f40a240459082254c19b80a907ce0cc418989c7008a3bbc06ec75d12b9011618983310152210419b83e712a6271c1ba8045128902ae2c586fa808b15143798937008a130440d87db0ab101161898187112603c406c80dd0e06151437984b10aae0fac3d187dd0fc21f6c68387a110d612f40228ecf0e4e16541f285c10ece178c42183d701561dfa4e3c9c706ea053c4b186f30a8a036c260881b0fb603bc6778964938f1bcc06d89570a8a1304683886d10361f6c4f080ef19d633bc6fe49578e022caa4a9c33710820cc44a983751485254e50b83130eba38841b38a42929f03c43f1ce4b0fc633ba43aced507712106054892c8fdb139421247d9826e34723d2cc0d040a30f23d1c0f107d604b43f087ab02891e2e2f180650e931e4c424455b88d612aa231c42b08c503fe07f8e728ab3156c4a445438a06142c4a6451f926a1d6c498451d8cca1b3a26ec54d0e91130e2ac83d51d1d0ba640584dc819f1454252857681530cc419b80a9019e24a4261854f02221bcc158851d01b61be4174451d8de6130c28181eb0a9e0444189851d0a3e15242a183b7097a206c3ed855b87d624da28fc54f0aea140c25881eb0a3e1c0c49b89510aba03c424a8cef12a61f841ea87a08a87153c088851d0a3f15cc4a7451d8eb21dcc77744c38a9e044447d434982620bae21c854085d32d6415b8131028107ae2a781e9825e0502088c1350281033e19888f0815304441a483310152258c1988337015223b40a7894481530cdc1f3834903d607a406b88b50152284c0a7895681530cdc1898187096203c42ae87030a3a25644f486f3056204b467787dd0fc20dcc3ec8d07019e1e943d587a113760ba417584c31d460514054884b003a0104742451d8a8a03c437984c110361f6c0a78cef129104460f58773066e153c72484fd0ae60d2419880d7062622d445088f112521c0c076855d0de60444489434986ea07ae2a183370a9e14743ac8e490a2a13f419881e901ae3bcc37c8dcd062623cc2ad81eb142e25744f08a0b01de0ac4546811083d7150c2a7851d0eb215d423d8e490a2a13f41988ef30eb60d244eb89dd139e1d2454589d303d627521a4c331066e07a437c85430a3a153c06b8ef30eb6147c18987591c9213f428a855b0e6637340c383491251147e2a787591c9214546e6851f12b600d43a483ca8ab723cc4e389ed1292278c4f380ef0ab6044228ec6f9066207a46e6833701ae0c4c71088f30de6140c75287270a3a21b468384c3076a21d22a1c6f9066207a46e6833701ae0c4c0c385430fda0f9c3c587031c4227b43d189e88fdb061c198833701ae07a46e686f90a860c4c1f38e210fda2874379873310811fb62a287ec8a8737f41f38e0b13b2256450e8a1301de1ccc67786f30fba0d2468385430981382e3ae89349bfb27b43ae89e899033024605871b18052726102821304223082082c20b041a3142068c0d1020927160048e5e938700cc4aac5b502c520862ee86a28f17272438089c287d703c467743e78a122552088c4b107ce206c4108d0710461e2c436811107d61ca24e1c9c5138627243d1c6f31655134e01a83d087cf12c426984c307ce04443d1878b104621dc76f43e787ce0fcc411886b0e512556281850d12a931ee2a484c0981f105c20284fa97bf173c2e684fa97b32f6423942e986ba0ba25ecc26f08e12d062da86fa96571d743974b27840a212a591c20b0422302a58ecb1d1646388c63c4b23859a0b445df4b1d97a631ec666487f90fe15aa58bc5b1045a058a4a3c5650ac60e52479c70111e51cbe2a28ea483d30cdc1b286f906d207a41988313005a03a400980d3027e12dc06b872f0146251c3808929123a2a3e2818a538de61524752472f826a294c1ab872f151d251e50b8a0f13c2140c2a4894695630edc25f4a8f925224d447888a10de6382a479c70311e51fa628187e89487255c0a7896c8fdb1fb44a3c7030fd11fb628189e10de61c0475247eb8e4e37f42b547e98de63a923eac7010e06251a1b0c6e119c907a609f8337005a03a4009836903d21d6405289350eba1d6c4968749126107ae1db880e83d30cdc1b3836506d20eac0c38a431de61be41a8873d0e7600b4074801300220d0c06081e903d62cec612823511cd07ae37c8ef318a907a619b802d01d2004400980c104061be40698397030e) (ReplayFast.packedGroup 6 0x3027d0c285050622e27cfc0e101ce0052602c5e70bda38723f3c7e702812f3e5ca810518092c8661b8cc504162f3a4e6c7030e0227324fac6f313e92c5659b8b1504162c827cecc150e3e30da7cdc1ff0b06058a1a4c013096e0d227cccad30a2639bc4394eab89ce3aaa73dce7b1f32084c1028c369f33318c1068c089f2f160c2c385f881ab03cc06a4f9589be13b40924e5989ca39627c9c0f700b92dde3808b769f2313ac25a82bd0621390e2718e429f1f3e3c1cd83a118ad3e3e624839d19213e3621384210b520f427c5c5530a2638aa7c4c04b1f0f009403f4f858a32048c092807906713e0e496880982a222d2396c51915a60394207812287ef1234240892080d720241fb406980d2000403547258e4a135c3964e05891617747024f8190d6383c6714e2d8e02190c3a38e2d08c53df65048f7d13b939063798503050a177c7208ec09eff1c0c6ca83ea9efb1c0c5bb4f7b81ee01bc0914e2b95a621cc2d987a3079907de0fb81f101492dde2858549076e1bcc5bb487381ca34f225fc48b097d02ae2c180aa897f15241db83fd8a1a38ac2ee886d10e6341c40584bf02120ff27bcc515093215c2529c50d01b6294a786c4e30ae12ac62a48ab09dff22340a8889c89ab0c8426a4ee1832a3bfa237c52908dd34de2848d369c0b14047024e538a02394a17bc70910f103ee07d814a85bf0b7c17b4105840a0412671c75f19c52b3e2a28ace9d4706ec7704e8f8b963a8a71bc5d31d1d376e0268f0c97cb18545f24c7f805231fa2a1c50d0a85215e2b188569b43087c6ed43478a1e0d1a41bc33301f220da5fbc7010e85210623b847507c221025e3c4b31b412dde71b84bc88df02542374b758276052a579caf316ea0b641718baa96eb322c66282dd17712bce64f8bcf05aa3312569c55315e5152e287854b1c2d2b1e5638ad30336069c5bb4b0785ee0b2c6474ae998fa2d7c1618b4895bb071c0af4ac7960e2fdc0c68bc68fd7151c3f54839958e2ba441c8b75033e2b727bbc0a91a153dd61a785409ee70dac19e4f019df208ba6d9c2a307652eb63888bac98eb312c598823518352bce2898af297bb04bc2a04ae9958e2ba45c9818d17b931b60e48d48975b03e427d4ba1974231b45d682c9191931b616182c117752e865d08c6d05aa31d2621c163053e058256bc08d1b652b3e27f856a94db2e4c62182d5189d148e5638ad70a462ea40d48ace8a472b5c5c943478a9613321a2c3470a460d12532c8d5015a2332525c0930c2a3c02520c3cf08b128f65208a4b14da084451e4a4b840e292a520ca7f1482082c5324e4d811a39341b28da29edf3dbc4d64f718b4e17e2541c009149f003c0524a45948a293c10882171505293e5208215149d361e01885af1b0d2a2652b8ab904222a227b7c9a70c8626aa53cca7904162ae277ec5d1036216ac0af800903012b065608ab9042e295a54ac08d1c991ba6374858c94eb29d4536820d155529d6105821714e929860218efc94b7013c03d4a4b840a29221cfca4b073a0e7c5444a4b94fe0e9c55c4a45955629fc1098a489473291451c8a4b0316298251cc199034a28e2522ca5b152a063c5224f6d83821b427b5c08d03f13da61808f678ba205fa7b2c5ab039e00a40af4f5383863d4a7b1c82710853d863d9879300c53d7e0328f5d8f261eca7adc1d50d920aba7acc45d12453d5e2e881829eab013c02582709ea7174402781829ea3180c0f64f339e66158c2af8a011e9f1d744fc4d299a52373a7a6c5d302fd3d2e02a817c9e9318043124f4788ba33d27a2ca4914fe062452f4f43804e01fa7a0c04f02f93cfe2e881809e7b1d744c849758c8a190c4ba44f38d0e0a22278c4f10ac613cc2b283110725032e12f80ca9e7700fc7914f398ba6060279bc7d105153cd601f816e9e67158c2af875f1e631dac50e4f118ac215940448f109e5f18140f64f2d8d0e3cae2de85e29e530d2c1c74f278086091479146db8db61e0a792c10f00c53c8e2e2816c9e43021c7784f1f8eba286278ec0930ce93c6e0328f198f221f4a78bc16d1e2b178c789c8290f7d3c4602580c2911f228c462814f111d3c3e2e98d7a819715842b2809300aa032a26dc5df04f60c8462142f785ae0b6c5de42f585ee136c17a4f0d82260342785c09304be07f2784c01b02ad3c1e02d805508e53c1669986249e07103c6a64ef18c0a08dc1458ef103d93bfe0218efe9e03099c0fe4eff8b863bf611c828b0f8205b277dc5790afa18925aac06510061e52444c88916aa0b845ce488985960b245a248378a2e04923a2c6090c691ca6399874489ab1c0c2f0872888bf221c4448815106e117c26a856a9df302341004e23805616a420a83cc92770c9c18c832912752f9612781fc95e703942664ad795ae062c0d18adc95af2bcc0c68be4958f2b5c0d08195035a2b1a56bce23034e063c56b4e239c462b2a77bcef7183e2edc1028c4e9def3bdc103821117053bde5c9820b18053bd630a8ee49ddf198c25386d68fd7142424687ea9dbf30cc1058bca9d9f063c0ca8b8e9d471a946f347eb8ece1faa747c26102fd224e47b8893029e229a742c045067939ee5c48bcf04122e62739c24f1cbf18540fd4e2383362dc263fc1c702b531f663e8c7f17460b7c5a14c7f85ba0b6c5ac4c7d98de2d541738b9c98d731ac6388c830e3e))) (q (q (ReplayFast.packedGroup 6 0x1dd4776843b0a2e0ccc71d88371d7603e4094806d01c60dac4d589eb813638224d5c43b014a37244d58089142a27ac50489bf06ba3f3a394ca070a061bcc63d881b1c1e26cc4f1872914153ad62c084d29cf708844e14d1f8a063a92359c009014911ce23c86b308e5251604486348d47089c63f463580960302292c0e515a60cdc090807900563e621fec0451fed00d601a892d11421a8c33c854f07fa15cc29280810bf62512292c0450c690ff63b986a30a9e0ff428a8f790ae211ec49484b10a9224d42928365124a347c47345258aba23ec29289249a7b103c20681e30a4700dc75a43fd9226122c4948549076e042c29183fc9a3f02b4716410b8216043c70249459192251448946a38d462282529c6a90ead14960968733085614945fb46a38d460c4c68f89350e02294c4944d1f8d460dbc74249458bc2018458546a392621dd431ac3290df23bcc65144db8b06161c2fa43eb806605820bcc41b0bf503460198fc8806b03444968dfd075a37f41d7843b0dd6152c3518edb1bfa1dd42a9855f096604d431a877306c60d942a9843b0c7e1bac2a5850f1a7a00d44408143128a026c1f58d4d1ada3de40bc43eb81361bac2878d3d0a9600d47cf88f111ce0fac26d88c8928b1bac430901115e51a8e6fe83ad0dd610ec73d854b0a1e34f476d8dfd075e18fc01a88810ee6050c4a2809b1a3e1a8c4504d1f806a22047818d6d1fbe3e7a351c0ed013637f41d786eb0a1e34f42a580350c7e11ec3b98f9f1a3e0fac1b588c90d4609ec4734945928a2282351c93511921a8c4734edb9bfa3aa63ba89309cf71bac28790011a79347e49a88fb0fc623c24bac5830b0a1cfa39dc0d305791b962a984d11a7e3f4c75043eb9d5201c40f140d1925a37f41d683eb1bfa10ec1d780d08a471c0449a42eb938635342a540d18aa6044407080e7026a37f43ba87730a1e18fc2af84b302860d8c1b280d101361cec7bc81791192266417586e50a4635b47e3854a8dcb157c25988810a96377c2d384391d961502175c50f0abe12cc6ed840f080e13ec2a586dd0dee160438a417981ce04d4287855f0aa612cc1758975044205647cf807107ba078402c817909f6344c372871485d7157c25988810bde152c7658ddf05d525d60f181db1bb601c44a1473b8a1e157c259873b12ea3aa404088c90a4626660be817f00b237c24bacd4d0a96371c7fd473b91023b342a540d19262039c2a9863f0abe12cc0a18e91014a1cec39e834d001e03444cc8f790ce6347c0ad807b02fa25d42918df7181d347e07384b31ff23b6c2a58861081e078a4ccc0e7014a003c74089990bf6056c0be85231191266607384b31ff2152c4408d4d1d5125d64cc897517410fae6fe83ad07d5326628784cf1cde0d1a1f5cdfd075e0faa4a2c32911b2187c645882b86ba23ea1f5cdfd0ee620ac1f58945128325744a7894887d723cc28683290e4e21ac3ed88fb07d623c2415c43b1bfa1dcc3ba882b0c7e154c80980e7200239ec04d8d1f0a96220464c8329064e3e7c4a081772012078268fc13d1a3d326664f8c470d26326268fcdfd0ee618fc2af84b31fca377c2a08fef087216d423280fd0dee1b7468f4e7b81ce157c2a984b308763a446e48fe50a96218473d88d8a00337f43ba855f0aa612cc80050138a1e18fc2af8553096610ec26783470b6605043d18ea102660ffc37b86dd01fa13ea808c61f11b13a9e2d98ea09057287c4ad89eb0e021ccc2868bf7110a20ac753500f81320802806c3dd178d402e1088bd09ffb183c0ff46a38bbe1a8a31acffd0b5e150439e86349fd3161439f8fe8a0132204781840f1d5122062068880a00f33ec2a0500586ae0d8c672500388d21502800cfe70a9616bc7fe86350c163ffe09e85409ffb16bc30686349ff716d41108ecb06ad3fe64e180a51fd2003c76585810b4e06140ed4ff7853e0eca7fac5870c693fce11c88ba9fe31dd46d94fef845e0dac1004fed8dbe1cfa7f5c3dd00e210927f4c54f0abe3a426efc5831bbd3f9e7e88dbc9fcb1b7c39f85831d953f8e025807a9fc3323c1708bae92671c0c4994fdf83c205dc0ba8394993b311464b868719393f7610e8dc89fb708ac31d4fd989c215027ebc5631a6202342a0873703fd3f563708fb29fa716b42d784d09fa316142c586349f9f0edc63a445f885611fc325845f0e8d3f361ee84269f97053c4504fc98b62058a0bdc17b12f13f1e2da8160924f154c69f89269d07198c7414fc5984e302c1088b8a9f870f8423c4fc18aa615027dfcc7f177d3ef61948a5292af154c4ab8d3c8a4302fc00a443f90661484406843e9d07215c2ac853b086a17ac7414fbb8a5214f40a04f9d83c60094754cea903c522ce284854711653aa6754807c9ddf3bbc3674cd19f3a30ba616ccb9185a083c6684fb981ae3ec24efc0ef0fc524ce38089de91671bcc45948f992661f8c47c4fb781ca3eda763c7031d8d3ede56985131c1a00c47cc8f7b1a193ed60dd8d09809e01fa459c489076e34242b5489f913e22ca7d9c5b50ded3a6e1108d50924f3534268474391f224cc49387010e661bcc74d87429eff0c647bf4fb191de249c4798319151d3ebe244891090e7144c4394fad8de6130244fc92b029e227a7d5c0e51f3221bc0914fa984fa0dfc4734fa78bba177c45f4fa58c8e118a7d1c0090016) (ReplayFast.packedGroup 6 0x24a4505c913076e2472503c8e704fa24c24f9c27511cd13462268eba878f0f1c26849cd8a9a128c2b8484f909e3e8446349cb80aa0302475c8eb0cc61274294852b08e213d43ab49ad826a3832436c54d10d921de0a688a090db2b7c2b884a30eed207e1c28d20902713a42a047258fe61c92405c6f919991fde0a889188feb039409147cd8f9a280c2f089888f9b177c2ee89828f13153424a8f0d0dfd1c9e37c853b0a563b2c1e385ad08b11c8e3f787b4899f074c2fd44c18ede137225ec7890fe90f0e245872285f3204c06b8e98806b24b42a789ad0a2e10ec01a8e2b05f100d601a89ad125a145c2a785710abe01e417c84b3078a2b4c07284cf0e5a0f0c7618ecb1a1a1f3201ac4bd135a00d421d833909820be4323cad31f3203940158120898300d425e8339135a24b428b854f0ae20be456980e5081e048225ec43b125a153c4d6851701f212f47d582f8897b26b449685170a9e15c407c872d05f324a417c89ad125a3b4c01a8777006a1fdc17c84c1139a26b449685170a9e15c44e584bc898326b449682f91da600d43bb89ad125a03e428b8647062604a402f812501ae1fdc2a485030972153c2b8847b006a129424e89f50982207c40589ef076e0fe41ea89f2897b140c25c84a513ea1c9c4368d07097a0edc4f747f7864a191e17c89ad125a3b4c01a877705f226b449685170a9e15c4252893516ee244a17cc03512121bcc1928a070c8e152428188f10e0603c4752872710d621dc3ed87f705f233bc16588fb1f520ea2503c92d135a27ae769876f1261191e379892d135a153c769876f0a2e15c423d89310e46244c28b857108f63bb47bc88c9124a3904323838511cd1c8e2a483b70bba1c8a4e5c319139512f6281854909791c4e3898e60939f08846e447cd8a82023c75547238a161c8a123c7cd048d26b601a8933114126ae28a84990add26a63338474934335344d083cc8e4712f440f8d07101621b439149a78c3210e24d2cc41043a30424d1c50f099d26862d7822e92cf074c1a04933829a2422475c76f151522263888756907308145df472992ce04aa2f4c703063a1c9a269c5a50be504ce33a900f02661502075c5811bc102a64448ba718d20b3c5ae40738f46343201ac035125a3b4c1d68ed3075e02a42a780730222038c06f813508763edc3948ed30eea1dcc28b85710abe0d9407581130bd2026c7dc84d30bdf01bc70444d38df210ec2fd84a900fe3e9c1f085ef09a613ec41c81610b02161438a483989a608bc5798a6d06960d44340854108ce2e822f7cfd1152a20e415d84fb0a6e0d5a2f4c6f901ae11ec21d80a5001e3d0c7d88f79134d03ae039843b1f6e02a41b2854f0222038c06b87290a2e3b4c3ba87730abe04a427680f7133227ac1b286f90abe10ec0ad8dc91d220d347d880eb1ef2310a075c5fb1f4e03aa054c43b00e63edc37c854f0222038c06b87290a2e15c476987750ee60ebc054836500be01e403684a91c1210dc04d80890c7603242f481cf1f6217bc57945e9887618ec06b81db02c6339c2c0866f1f6217a42f7c61f1db517a664e831911d638144e743d38de62852064c18507be174c23c40a98a2e04a407b8fb70a9e044407185711da61dd43b9855f02860d940648d3d015217bc2f4818503b2058c04d8eaa81930d9409480f709ee13b40888135095210dc2a0873d0192366c23c40c98cde35fc2e981e080e71ca476987750ee601cc06480d701ca281c1e948f99be2060a41ccfd10e2a1b8e2c08ff489a72a8455d82d915250f4e49989aa81d720e477b88b88193145c092812101ee032403a8742819301cc28b812501ee3e1c09040738e52153c28b857108f63b4c3ba87730abe10ec03980c900f201b425489eb075e10ec29280d700f2299431d811300da373407186f9086e34340758a0b07a61502075c143072a29940758a65087618ec37c83d387a6187c4d089a3129e26b21e9caa7157a0b6454b40eb8876029431d86f91d2225d40b181db1be209ac37183d315e62e8430f867b1352394c4d240c98e5201cc6e680e3087614942a785171da61dd43b9855f025203ac07b80c91ef2134c2f78c7b0df223e40b18d030532310e3398c429a071be40a181d9072a09ac621c43b0c762bcc5d0861f1edd134e07b84ed01c602a470484d3013625d474840c98a2e04a407b80e31da61dd43b9854f0ae2157c6218e090952026c27b84ed1d2202944ba80890192340a621c517025203dc0718c4318f7026c7344c438a2e04a427680e31da61dcc62181e302c6339c7f44c438a2e04a407b84f701c63b4c3ba87730a9e15c42af82990952343421b8c7b014a310c04481df1a1e11e221bc4371c11282e29b8a0a91f323e44ee4c7b81ee13b44ba8e09086e1502532c9dd142a0c647be483783b2374c0f140738a2e048476180730e873434701472986c61ca476987730eea20dc19980d71c761d0c503c9290a061bcc63d8d0710da3b0446449a7887618ec0ad8af30c3e269c49a8a651c591d0e06b8a150a0615243a149ab942a2a3c19389948e53145c769854f0ee61dd441b80e301be035c07c8333025238ec2af8eed00da0ebc1b589ab13d610ec0528dc9140e06d40e1805f0e523bdc76dc9a51c0a26a2503cf91140e33a4505cbdf12ea17ca394c5dd0e51281e7c881db19d225d40b149ab9da6)) (q (ReplayFast.packedGroup 6 0x1dcc72280e501be39543b786f910d217ec3ac854f0ace158c09e83871de6317c62a8b990bfa00d416487cd187e11148034869950a29f41718a3e8e27145c76987730226391407286f901c61dbc2a78e551b1628dc38880f90ac629ec3898c0f07fe0f74734809b19d218ec2dc8e1c8227044c06b8e0310d201d40378d0c94f7158c5d6486f81ee219a434c02500fe044c06b85171d923b4c3b9886f06721be44348a379de62a12089ced30ee6145c830886f0df2044c01289f500fe03dc0288a37023229ea089d0611da6145c2b18a8516a6038c089874d09f6014403f50619caa103c56990610df204f47798b52a0c3145c72a840f15a6101c76987731c061be4089811920c227d453dc5630e9a13ec53d839b14f941862b18a8520c10246048812f018528de51b85631d9201fc08b805120c31d3427d4abb8b022aea82fc0ab1cf141762a78d3e90df153c72a851715a621bc207844d1f31416e3c98068a0b31bcc4dc5057a0ae346c1c5505781f203d41c54d3f81e634fa82ac61108ce10e2829c0df01c601e40368015086e10cc25450518d960aaa801c1472005413e09a83510e51397e1bd8fa51cbe1d5a826d04d0a3632c433d8cb2a09b32d465e86911985041682689c9020a2ffa826cb8f177208245bf504b99222efc0c58bf49fc33f84390871d197d3f86666871f19812d760d1819716e5217e5ae885f1fc12e761718b9ca0930b346374c6998d20b1c16e8b9e98d32e9c1688c68a08f0b7c42f8c8ea08b034c67283630579410e32d8ec4a07b046481e504180363cd481fcdc302ad40f601381d11fc540ee11d8650a07306f479f40cf8eea033a81bc77509b939de73b858c904309f4410503580b60602819c1c300fd395628b8e54a063331c5df820d184d40be317858ca05b0a243e987851e4d40ae0fe836503fd364e6c98dcaa053097c2e88d7aa04b16a41e75013887a0fbc1dc4a1b8a2e15da248c67f08ba12420c1c4e7060a060a4fdca1b13fe1d9c3ad89fa9ce3107472841839b3a060c02c84fa9baf1af46f345cd84ae09642e64c77882a404a5d1c9bb0ed626c2470c45d11c10e4e738839296b317140c48a608017003c005807e8b9b0c0c0eb83392042375c0eb85cd1bce1af4726827085970b2c63b902505c60b245ac42cba0520b2c5de82d3173d0b2e16582e5174540a65a18b47059a2d22812cc7716ae0b445b44c7785ce0b841678c769c17382c4964df7801e002c03d4dd78606075c8128339060617340eb83731bae37dc20d85850bf1375e18185cd075a0dcc3698dd71bed409e3408f48a04b0c0c0eb83ab0671408e33f8f4896c3408c00f802316c1408e5a38021176540861838f52a03f04640a0501d823e1074040501b882e17ea7aec01d1eba019280cc0871b9e02c43ce87c68f7f1efc3e4901782da00140f650158cc638bc76e50138b5217e2210c5191b5e00540378420a01f1dd4545500980961702764c1251d920482434c5630e2221a26dbc20d1b6d3bfe17e82b68fef24043fb88ac96b73bfc44a4b4ba0122d6c5a582cb17492d6e17082c916b540265df8b6b059e31e2800cb0507e632ba7fdc0230f5e1ff4425861f07713fe621a8478850b239414288dc9fef004400980c492231a741fa891099bf1a1c3498cde93ff286c4ff875d13ed286e3af87690ed6286a7facc55059630fa7f7c76713293c6678c80689ebb3d744254d6d9ada05842d584249fd3024c1004fe583c6076c02781849fbf00a46c14145812607e2096c6e1057103c609680f102893f4e2c885c307ea1a442f14fd18b2a20bc7e7c3b91f871ff43dc4f7b8b461ff47bd4137811201ec00a8635026e03527dcc61703fd31be7dc8ba318ee0b546374fb99f722ef41618c8e9f730b041648bae9f631dcc6fe4e3b866638ea7d6c12f1d3a052a7d5c47108ea0f840604fa9808608e40b64b45968a0b4c5d74fa58c2e07ea7d0c7090eca21fa7c8c4b3096a1bf217dc70306420bea7bfc37b0e22080430b87569efb1ce43ab4f0386023c0a7bdc0db07753dbe1f983b89e1b0d2c33a422384463f22781c269036605f25afc11d06752d765ae8b5f05c62d12771c61903f902fe05f8ec09d0b3a1419d4edb89023e9226ac50b09a911be29e846e956314045584ec38a323dea07dc13701f536a630c900e9b4f0c2412e834b1b4e36a41004e758ac239d2397c5030e5d0f1e4aa83c702c53b062178fc290271584217849710261bfa720c5091c813a962f58ea49d5f00bc4e74ea58bca163274cc6631c7939866628c2504123152529c6bf14a5397621784749ca71bcc7634e418a8a3eb24ebc6f313ad05d60ba8f929c7b10bc7714e2d8ac238f2650cc911942083c60c4e2b815a2492290c451089211c205cc0b90a4138a65aa83b89c4b178c1dc8e058ffa2112249c42f09263b126bfc58d085238a21e1c6f3078534fe27680f71c49117e2a3845e8fd71bcc3f54d3d81ca0482687ce1b1c2912fe2728eae8217042c25f432986520c9c49e4d038e52025c0fe43c98a263b0c26683c9002933be3f787be8e571c0439540338066056a671c82d10b1327628186f31efd31ee3808e5d19c5310e0c98f3a97433e7c69f4b7780663f1a1fcc3d508fa0fe217dc0f105f52af62d785ad1c2d2aee2c38636952f1b1c3be4a9380960052436c51710d929b612181ee94cb) (ReplayFast.packedGroup 6 0x410e13590669feb18247fa501d886a410a6d6c1d72039167e2cf8dac9ed307047b44dbb8dba36ea786c2651e1911be29a846ea11b00a48464ee3844e31b2116c22d1c41269e04c89a69af70264771455184be35ec2c38f0a879315441e441338c2a04ca1e3c551078d394e2818e5286530c941944f3d80460ef26c0c947030a01646c04067821a019a78ec5550aa60f4243ac5a310ea212a787c04f1e693b461c6908907291f560188d8708aa1f54768426d84da3c3a68ec59d02ad2ebe11a80871ea12ea65d88ba90e362eba685c47f1245227668e889c80ef07640ed80770be52fe63d88b3f8b3a3c2258dc59b1a160ef203ac51900ea048a43ec87d17f208f458d487d847608e459f48359e7a232a3e0c2671e391d1e3e882888ad70a243e0816a89b3192c3a344d788fe151c26b84d90ad620d443e487f8e021424399875d10fd301e6118c0704222e1a600cc1d180208445c049ed8a2227b253dc51914f53f7e6138c570412331a63ec3471386152a5a2c26d01892ba65748c7d058e0b445a24b9d98de3f7c5ce8c689fbf31bc16c8c689613155422c438f826a0e3a266c51309992c1e0308b0895d331f45838ae89e63073c7ef4d338c0216743118d331e1119563078f0a8ca7194c2be865494033cc4500509584a635ea849c7ef0f911e7e300879ea1230fd403445938b260fcc6d6508f84362b72846c1cb1f8d422e2268a36a1130dc44735087845231b2359c54f201d0fe62738d0487ab022435985c085d30f5417483f893831d744e05085875a3b4a2abc55702c1420e566819316e542060ce8be09dd3076477481e291d715042228e908e5f1dbc47547038de61c0c18c872ea0ff145c3ba8d04a0fb096c1554a439cca26ba378cdc31e111bb637886ed148541ee2a68ade942f285c4aa406b8a020edc23e83d500d541e61268144a0ef234c24488d0a0eb106c257507381ee04a27c9c3e11f2541c6699884a95eb12e437c4957803a255a570c6590c352b0e57a8ae104862b0a837cb5d15b541b65ed8b25047e2ffa835c4b7096614e43f3506984d63d32833c3011e99419601380e8a0c7126c76250618b4e1bd482ec5890bf1414e769833c9f5b04bc7d6802d0281405e23d90078a9e15d2801cdfd00893fd62d286a50c6d3e167d580c6910311344404f6f8b523a8279ac2551e713c5e086801900cd3c5627d830711f13b6e2e18eda9ddb16f42f188431ae609044174edb8bc63c4c66e479f8cfe171422e80b10ca21fbc3cf4db9806236e47484ed5904e1942764c6cb0ef93a7e0cd8e9e9d5735cc3ca8f350646019a74fc5c307e600742cd8fd1105e187c78a4dad804236b2722c03f0b86066c0b74117809a045c03d4e27831e170c0218f169c0309540c04dff881e34fe51b807c9a3f06f47134d0b8ffe188267dc8030f2a019a5d6ced3095d2e6642288491ef61e4c0334add80522b725a9c02b1da12a3e6ef863c946f3e641e54a1584a6272a508c5a3077627ae76a884a93cf009403e49dd81fe13ea4eace010bf126e62a980e503d104de0258025026d117e3b2845e8c27184c21c49af9da6044c3bb496d9d5604a24b4c46b0ce5255e2ca8f6e920317143028241202d233e6b98d4719ba15f46e544ef89de138c27b84e917be075420485f6903f307c5f6823f16691fa66658c2704822fd23d1c3250e021d7c3f4472d80f2342a392c05504be05f225ec76713f9127e07b8e9e88cb34c43078ddd03fd0f0e37588731de50be63018d9282270be448e87a3022609cc769876f0ac6028c1928e55093e3b4c3ac89311226236423285dd06be3bcc39242f98ac6119472a82f909323b4c3ac8567006a1dbc28b854f0eb21cb44b4896d078625c217cced30eb2159c01a843b0f46044c13987730ede395425488cf05f20bb418e8703103e3e14480896d14220e041c48d1b13ce26e40538359097a3b6a480c0d70eb22a3a40fc703063a0bb421d84a90eb20f4c7c280d7142a152468f42f99da61d642b380350ede0be44ee838712e10be64948ed30ede1dcc08988cf0876395425487590ace00d428185490de6207c1c48d1b070e26bc05389d51f0a0be476d481f903e258a467ced30eb2159c01a80f51169207e776881e8227044c3d1ced30ee62422396c563025e03d40a580b70e96400c05e84b71c12005401281228227044c769876f0f461cb476987590ace2364434c8b5109f00d4051891c8f470e24503472d82260a0c4f545fd909e233c45e8281120d044e2b184651de6044a232c54f1caa145c56980e510e61e8c4ab844d1d4e1b7c82e872c8227145c37c8465022604f46ff88688227145c37c84651da6153c62a8a8502261dbc72a85631c06038c06f85fd0a8234fc82981288bfb311c67d85fc88cb145c769877302261be42a7833510d22a1472a8e0301c6037c08a85630e9e1d343a584fb19d2150422284650872269c2c185870b16005415d805b00ae344c138905690d304d4098813d056e3fd45a944bd897a0ea23e6c8a9006a2402389c09501890b26379896c8227044c76987730a2e153c2b18e4501c60b2419c81290e9634fa2fec2c1187d0b2628b8ed30ee6044c72280df01c60b240ad85fd1ada026c6d745fd9da61dcc28b81131c8a038c164815b01ca1be406f876f1caa026c00a80a309520f8451b8a7a85933b4c38985170226)))) (q (q (q (ReplayFast.packedGroup 6 0x109e6d7842688c311741228f4e886b218463e41f58cb607d421a442b88561182188cc8d1822090c59641779bfa24a2081c10302ee0c42230c47d08c1264e130867689af10a473b445f8c96135c22f49879df23bf23f8c9b513a2059c4c344d993b6264c0b389bc87530ea43f884d89947003c0c24a6f8a9a29ba3f2c4fb1be240d22fbc5a90bed0d163ed87e50689320e3318e3e98e316042f68fe489972c942658bfe94e729cc5924c49888a113c2a04c01970a08ba240c1a3171d0d1617a8233068904e609c80bd0029118e2408462979f06245da4435886a186a5e1cf9703fd1d866458213174d0bde3b082f6974b18ac8174b6d952a20e216cc2d91972325416a82d717862ddc5b64713934e3c3a236c05709d21504236871293d727ac79e4b9185760b2a5c2c02f1b052c8e5828bbf034e33024e4cc011646082c4e44b2396462ed2163c2c718e22e9416e8c8296f7161482e42c7858e2ec41688ca2969f006c3c5c03f0b861e2a3d2cb4f059e1e925a7cb51040a2d3a5a6c20b04220b845a64b7989c613942ec4aef984608f458f4ad595aa2bbc7a98b79189206245f34b798316420256acbb1173606a40c88ad51ea62de2577cb7b15ee06745774b7b83463b5a2bcc5790af61942591cc01040e2e424e4cc1d040a313241ccfc5139220e462b49c99646081c5cd4105820a27245bd8207042a2e125bdcb95041e2dea4e4c1051392085c5e750cf839a3522866c08d03fd2dc6046902a96df2dbc5b8820716e52f565ea8bd7040a2f6a5eac21104162f52865c23917ad43260148fc895d300b40178ae89c2f00a40da815a942f285c70b50c797be17e2862cfb90a81430e0d48baaa18306dc6a450bf8052056a85ed0b7117142ee6f88de8930b26542ee8984a167399c2544997a166265a85ccdfd1da603a285bc29f119136462c48d90a16b231c24688c0a1671d6c4ca4fef9fde2642858c53b0ea611e2857c7770ae9304e2958756858f0b0c1638bd29347305c60c871b182521ee2a5887b13452d6e5ad90af02a6053445850af920a053c454504384ce012c235893c9e9319ec7a44e8b8cf63a2a49ec09301890cae821832b1279410e195832312f51ede03187b71e751ba62cb81a702ad052678686e880a7014c0a44f638ed226c2797c1b704d91e0610482350f022eba77ec22f020a2362749c5c31b251cee16f873b173929c65388ada957b2af436785a90b4e385a6c0c00d00fd35d67b1864e9ac337c46c04a7194e22fb25a0ccf317e929de11f824317e129ce5ed824518a529c60d38b7294df12542178e9294d7098c0a2477b8da21dea534c25f0289299e25a84b706960bf415f416b847605aa531c23d0515296652381a1154128ee0ca90ac946b06cc8214a2f8c1239e2510c30104d23d2a4a6c1b51bd105ae2e2816a89e706ac279493f846e3cba171c80110a6212477d85e2821b38142f1406794d614e429b84b5096e04341ab82bb05da0c2417e8a5900ce298c534839903220b8c51d877f14e6085449f8f31213e29c451786930b8608e42b5493f85c628ec0178a69096612dc09480e905ae28d2094c4ed09be04a2086c4b5096e0af45338a6b05c628ec259810c824f07346c1410d859a2d0453b406785c628ec11382e3147604346ba90af14420b8c51d810d138628d400c8187036207140e48a5914d229c401f85c3024e29bc1f980670f1a35cc0b782ed05de3584533412785c6218451d410d85c628ec53b810d024e07140e4893f14d1049e1718033147504361718a3b021a29a40e281271a9229c2093ca3505c628ec0868a69038a34d453784bb215e13b426f812309d2137c85785db084a288453783f3096604244a6410da15e28d41718a3b09da137c1898127021a072449fc71f14e104368578a21021a0b8c51d84b31a6a29bc25d893f032e06bc52c8a7104a23bf2857c2e3147631fc1718227147542b62e18fa8a157165c0c785c30bc53ac629c8eb0a1530a440a98068a14f1abc2ad4c438476310a171d0a705c629aa832c11920c93f461f98fd0a14f29dc25986f88ce31aac3048670a14b106c7c350a387021de2850c03b00c93e462d38f90a13f009425b8a9381122a4a824d049149a083c51d5049842e082c5394fd989be3f627e0c18d1e9d124621e84909e9f17147938cd399de1942637cf270f7a1e740584c698b7a006c0d383f507cf0f9c0ab4bfb8b02160c3374b6989663f02500cbfb19b6066c586485f9402217c7a74b4992161234487456189ea1d54238446d8ac213a4236854090bf1d7c50042d9992a32e416c8cd287170e2c44483908f4f0b2c3d382df90be2d2416f8b4705ba2da25cecb9d18d231ba1e9c3d30ed227d25ced04917392d2642f82df05aa0b645a4509d8b8a410267cccf907153dd64258d1d19513c3e1a88f74903306ec7874491a0260fbc69d8819092131861f6887498bb427462e868f18c1427633e868318b538ae71588e6a1370fcc1dd50998d7a3f6a5a2c08908d601545a24e898b2216f441e8e890bc5425e35b855a830713e40c1501984864062470c23d11c13f4600e8fd09ff7168c7fd4f7b803e3dea43ac02310e901ae2a4806a95c31cdc570417580da05d2508c0231421397e3888e5ea027166c8094db78b3a36da43cc76310f1337e34d8cde9e7b168c79e4baf84122eba833c3ad2005) (ReplayFast.packedGroup 6 0x429c33c845b199618040208bf5036e0582020cc4319de404a01ecb05198e434c5df801b0b3a00f462b819f04262cfc3d987b50f2620a402083e321422cf42008cc10d263cb48558ccb17ea09b4679830103c5100600d8213033e2cfc3d9879307c616742008cb90d3201a40a98e1e8803006c109819f167e1ecc3c983e321422cf42b390a719961a046994041960a331c5df90d3007a315c109819f167e1ebc3e887b510521ecc3c9859d0036159c020840119821a4c2d4900121423cb48558b3d19962d145fa45a9998e2efc62b8213033e2cfc3d68d47006216a4613822f175e3a7459e45a980620f2c2a9808d156a2ae425784a70d9e119c3338f0f0ce9104608780688803434c5df8c57033e331c1098b3f0f661e4c3d787d10082159c2008c27095e19e43578ccb046e0a2a200cc570426067c59f87af0fa21eb46b9859d0036434c2b384af0cf21abc6658c4317ea298c59e90290382060e7c78e1e8083315c6638cb90d324414854403d977e2c146638183041a309c01e8b23031a068c5fa8c9104923da201eccc7177e060c1068c27011a080c5f28ccb0b3a2c142b3803d07c6010465c8fdd005a00c45b58caf080233045278b9900762cf45a5824d1cd510067ee8031195e0f8c0468be519961b2420284ab08b610046bd8f6b055611e41b38fa288031804118824d04922cf45fa8fc11e4e3fec3dc404187c60834613808d04062f94665859d003611ec0208b3d19fe00ec22e80650f1a1e546b988291e4e293c5fa8cc1037a2632020c08d17ca371412686191d8a0f5201eccc7011a2f9466586010b3a006c2b38ab3156e100465c8fdd095e129c01680310cf21b2422d8b6b195e330420883f30b7a210c4228b990afe209c3fe803d0082193417383bb0e0a1cc416784ff0db510060468be5080232bc0188fdc880344146658cc70cfe11ec21e8f471306280c40186cd0f2a3f742df802d16d5060e5df859d160a006c2b384011972060c59f85a90f661ed444080310f261e1c4148cc11fba309c70083e3149e332c84b90a11679380665c8567095e19e467b4183977e2c1455a8ab9030e2c8c0c681a30d922fd464884ab095e174480d818307b213ec18382511331293e33d8f2a8b7f06f40e98bf5192200fc78b45a9995e32e42b38b050b3a212c3da8829082212bc1f18a11159e20c427f8ab3156e16a46608f5d007a00ec0208b3d1046425c2df8ccb0cf6178a2d4cf5d007600fc88044118cf21b2435b8cc119960fcc7954401977e2c1455a8ab908f6445c65780311c02061c591818d03463dbc2d4841108022fd46488f8d0ba2060c5e383070bea266447c8297149d380623d859d160a006c59f87b30f6a1e4c41491190b0216a42d98cc1199a0fd43488a2f0bc61c7c0328bf50b7a324401c8ccb21be380288cc031160a3a841e883e30a22019401c803b007e2cf45fa885d04a6381c2e05117977e167458283ef087a3d1c43a8801030e2c8c0c681a310a62fd464890230ba2332c35882551ece0bfc6f28b1c8af73bc4665911505161f4c3e788471a8e07b42bd857d0bc5445611a8233167a2fd40da826ca227080c43051118b6208a456e510f840631fa886c6a90ab5442e84b8819167a2fd40c788cf0f5a212a7e4c2031f913ebe1f683b8951b00a40258a8d039e01fa247c48f091a3eba884c2030c75123e48d848f1215440e65c8cc70dae10f488151078b5e3a82882c3f507de3304881cf6f195d18e631c860f1071440659e885d17e9347e5828bbf164606342d28d1f17e943fe0c78cc0a1fb0f8c0ea81bb081e33045fa8cb90d2242aa87dcab5157243d47ef50f99982400445f428591920e5c13c8284a1ef022459e50f5811a04aa879cbf50c023d3a878d0030765438e0e381c921c517261f184a680931724024816ca1df28ec5fa448b891624aa876cd731ac543ae10180a4a1d300947f150e78cc642c43ab50e584060aba871d0011981438630b8fe8891724642458b48a1bf061c0e981d1038a06e46608b05177e2fd42cb8f0907ae42aa497c4bb195d23de49788f713be23b246ec8df00c222ea454c8a911ba02b448150dd85360ce286bd0d712dd436e5588928913300d444c4b41846608d411b8b40a1b3026c10050d7806a246286ac877116919b62c1866ca1a724b46fe8e671d76299465750d1845e3c046c6cda91b1940466488bbf2096068c40c8b04943328648088a0c9bab16146ea509b8c2e1cfa845c431205542064ad861f12a127c65dc82c318e5190e4fe861f13e1118e3218462a0d722f403088fea0bb1dd46fe505583122efa820c15918e12d066658b41167940ee0db86d0a06b181401f85c5048240be0b68cef0c9d40b638f8c4e9c9f1da450c4345868a21aa17ac16705e9303e60785f28fe72fec53745e9863a1fcc2f4427d84fa393c43c424784fa21e432282469d1319ec744501d8062422a3cfc2450f3d404e2e2903a9fa706348204a8f8a6a2a3a7a4c5911e91124600e84909f8b165484d49bd8d0a26f27cbc52720d5060e2768182945f066c7e946e980361ba2353c6a7145d3d1e00e90129e070154781488180622202776c49b203911be297846e9daf096c71c4e8b813618ea3cfc0430f3d2e6600f8b989cef066c7764e27847240b2547c52920a9276e2cb8e2693a316b454749bd84863d1a4dac5bd1d15)) (q (ReplayFast.packedGroup 6 0x60e3bf818284cf00742ca90a10e923cb20c1cb05156a2ae40c18267062e108c0188d870b5e1f542a983db07b20f746868d650b1a18f404d8daf17421b7c1a443179982315c5828cb9177e006c34e819f0b2e0fd43c58bf5091e22fc48586d503c611fc4868667152a237c61383011681099e62b8bbf0b4a099c18b85a508021d1465c84010b4a2ad455c8ccb0d1a280c76285290a7a359a200c3e3033e006c33c86a50be2332c45c8225184e08dc778828b000a3c6a133c5a518ae32e45df848f1ede44143528caf1996099c18bc2031a5e20e2133c5a3033e3c247ae88d10f5a00141128d47127e309a0c1cb0518ae2efc2b381831982099c1f183170dd2080c41c8dc9011a2a547fe800d005a2dac5a582e7199a0ddc6e343178b2e067c00d87b30f6a1e4c41490a11e5a2cf48868cca84cf2efc2cb8b0518ae067c00d84af0d52332c8838caf20023cb44218845109235cc3d78793109642841018839167a19546218bf483072efc62b85a50d76060c10186388307220465785a30ace1aec25783e308f6067c00d861d1e12284443a87ad0f6615145678d731a8e1e4c41990a1101a2cf4220910d085a332c49f8c43184e2fd412f8a94807b434c01e81830d4600946638ab515722efc18b818704ce33040d2818f19222fd408b8ea3009e046408f88f905fe2d2a133c567177e099c65c8187004a3f74613820d0b3a180c55a8e23195e008c21e840107c610741dc880110a6408c3128ccb090e404448b81171cae36ec66689ed1de510067118caf087a00947ee8c270c06123c7c486790d622cf43128d291995099e0c38025156a2ae41338cc1034a063c6488bf5022e3a8c027811f00fe23e42038307860e13ea18bccc7004a3f74613820d0b3a159c2d48cb90802330434885bf07c60c5c85a86cd10322fd48558845105a33da18bc5a9197200947ee8c27041a0f8c2be8caf0c0607440dd90fd00f232445fa8843108a170c6b987af0af6347444e8001062e05ba2dfccc11972331c0128fdd184e180c83b848f05421b347c488190b7e2cf2200c1d5216a19e420045a9804a3f74613820d0b3a180c1338cc10b520f8c2078caf2216212c66586298f6a20a452745a984ce33040128fdd184e12bc35b8ccb0b7a15ec7c4807f167a013c6c98bf48af700947ee8c2703760a845fa80a51b2643da133c6c920e9060e01e802521a6315c0c18267030e3cc4660819503562fd4648804f211a333403d88730232148c5b5892f125100861dc802116d5119e08b807f080e106478a4267998e315c2b3826719721a6401289cf184e3f7c301846707c615ec66086d70b221c1485a81b517e915ee65c8cc71c46073c657843d1181119e2b382671972123c36b9103039e2302133cc57004a331c4e78c271fbe099c1f1841b1306330459e8693010e15ea133c025139e309c62b8cc7095e129c22d8a8d167a099c5d78cc10d9e1f1432f86670f0a253487742678cf2073c7b290a50d5e08840278ccb0fd243ca0c1cc57007a2ad455c8bbf0306061c0ce81a1031232446608bf5009e3d4c81083051ce23e1a0c1ccc718ae2efc109803d21a6060c1f1846719721a642be8caf1c461b5c46b8cc7177e315c109818307c632e42be8caf1c461b5c2b390b500f222740388cc10d3208bc1338b3d1dc2280c5fa8cff0ba609840c286151bde0dec780426798ae084c65c857d195e388c66086990b52332c13387c1128a0d9c0a989068b53084c744457d887a21d2233c3e304261674207841b195e330442586930f6a1e1c41485e30afa188a0c1ccc718ae2efc109818319721a6420086d7091d10062ce8e23195e212c21e83b78f6a1e1c3144183998e315c5df8213004a159c25784a708b610042d486cf167a199c0c18dc91d02309c51b8ad3046a32bc4cf899b076e26720c1c567095e129c663802518ae2efc22d84010d9e196c233865f0cce16a433c8ab9045e3c0409a8183195e0f2c7378b6906aa2c720c1cb3d1982331c62b8bbf04261674011884b0f5a35cc51d8bf51bd206fc0c144018cf2084c71186af195e332c42586010f5a209c8098bf5009e40ca01ec03d005e10041138b1717cb061c0ad4b17960a331c7718cc1044e00bc7ee80a5184e02243018b3d162e35645fa823f1d3e2e664308cae962f22e40d885bf9d262fd2200c03d005e2c148698c570802061c0d68d83198110060178401040637247ef44058406365a200cc57160a331c2b3840119821a4c2df8cb90dae101421185230a22381c501cd0b123516fe6638cc10b22315c34985bf07c6260c59e8ee10f022fd4613808d044234b46658f2d131b36645314983998e33042c88c570d2600bc04480a50442309c301870517ea2d1466586cf1e5a16f411b84ab1086116c76a47058466170c2f188290f7d16fe62b8cc70b7e16a658b84ae8803315c5828cc70b56100465c8699080a16a459e87811d36309a2d4c089198e315c65c8699005e02941108c27126232e462b86d30be23cbc4608bf508fe08cc4618667117510166a69105195e10f4485440198ae00bc5828567110232bc00e840107c6101459e90a10f1a351c5d785a8880b159c5828401082e10141f18881195e007401790a719961b6c5fa81b71ad91b6e01f8df31885100620085bf967a00bc25786790f0216a64e78c26880316ac01784af094e) (ReplayFast.packedGroup 6 0x181422a822d195e061c0da83ed0b2a1c145fa422382d600840f68029044505ae0b48cb90042315c01e843b177e05ac66081a1030711546308cae82d72efc0b48cb918ae332c346816b167a060c5ac8bf4830705a465c8c57177e05ac59e8ccb0d1a07b42e88f53038637a40c183dd033a09861808c90830700841bb8da282d7315c665802103da00f421d816b17ea062422a8183195e309c43a83e307b5060e1318a9482d700840f6803d156a2ae40e18f530ba2169401280891f1203f4204841d0bea13ec315870d1d4905a62bd80208093070c8144021804232e466385011982164462b8693009207b401e843b02d205ac5fa81950b8609bc2208183167a35a4613416b998e315c0da826d0ba62cf46f48261184e3f7c1db41698a02008465c8c57198e3304349804903da00f4665860102d2080c7ef8e1717ea065411d8349167a155413190fa82d3331c01085010dae315c660869302d10086280804903da00f46638cc10876113c2268445004205ac137c20304de3f7a0b5c59118ae1a4c21d816b17ea06542e18183184e09ae110826e82d706d42e9804784d637a2010ccaf198e330462b869300522acc55b8ccb0d9e18040108bf5008e080c7ef90fb02d6072c0ad416b811a332c62b8bf5047633040ca8ab5157232441318b3d1e9e3c3c7f0845b03fe39ec0558c7d1271011e11d81950b7a18042c88693136a3d241f883e5109a35cc413857f02d605b432787070e62011c4028bf6804300a46638c57009e06d403f807b07c600842d4c20302b500862c889b51e9206ac4288c911a760464010450180920fee79881ec85e7012c03f41838c0608cc77587be80932efc0c180490dae331c62b8cb90d32084c0b44183998e315c0248cb90d3200f45df82130b3a10ec1798bf503120fec6658441167a060c61386030466189442688511a8e1ec47a880031a39060e0c18a4a88831a6411c8a61051635f477d43fb8312084c2ce9023047621344288d730f623c8c0008d1c85e7331c62b804919721a645df82130b3a07b401e843b0ba2070c6f482f304da098459e8c27076f180c6958bae85e7331c62b804919721a645df82130da605a601e80a311ad01266638c57177e084c2ce81ed007a10ec2268caf00460124660869303420edc68e4049977e008c6638c57042616742ed82e317ea062468e887513d61eb43da85011ae61e1c8138ccb00921104613404988f6017c5598ab7011a410c59e823900863ea402481690b8e0fec403882305e63c3463c42e3809e070c85241ed85c61dfc0f6457b88a200f2171ccc703da2c1462b82e304063f7c2d48cb90af63bd46fa823117ea365c660882f1e2628ba2bdcccb10c215ea2d4cb05007a10ec2268caf0af6332c77a8df504622fd47e88d97198115ee657859b160a00f421d8d97198206b42add001091b255c7028a4e85c7331c62b82e319721a640c188d70dae365c0f642e3998e07b45828c57007a10ec2268caf0b36060c6cb8cc10d2606b480082e312ad1106301859b0f6a1e1c3134317836e2e120f6cb05007a07b462b8bbf033e006c21d845108aa32e465785a307de21d41dc82031072200c3ca90a100ca2cf401f865517e907b601e843b18ae331c5df859d04262c1400d819f1a3a1ed43c3902719961ebc3e881ed19721a64312828b0c0608c461380a31de907b601e843b18ae331c5df859d04262c1400d819f1a3a1ed43c3902719961eb46a3818303da2cf45d78c2704df099477a41ed977e315c1098a4b168a309c5fa823304de23320c1c0a3007b434c01e818303da0c5c8888bbe862f07b41158183004a02942208cc101123f746138317091a1aac7ed448d8b2e32e459e8ccb0d0a1174302824319ea216c42c88470f86373c0aa85bd1e9e178c5fa83e30376002a220c6bd1d150c5e0f68183004a0c5a0f6c77f03d910b622d85c887bb315c61388391e4107b60c181ed197200941ee8dc9014a20e4044808f20ee234c23f848d11aa39f446b43dd830607b465c8bbf18ae009410182250136309c1ee8cc10d3a06842cb844107c610b46578d870b5e3c742bd855b17e915ee0d0823302ad156e0278d0d1f3e05020abc5970b8642ac42188451ae61ebc0b6800102ad10b662b8023085a08cc5a08e1f17ea0c047c7444183422d4c65783ed141628421eec225184e080c7118caf07ba332c3528441030e3a3a220c48f07c6388c6578875216a12340e1842d04662fd21eec025156a2ae4346823707ba102420e842d030e06740c48c9117ea408408b84fa885b2c9c200c7af1e6d0f7601283db030e062403f804f17e90f6e59387ad1ae6351c4808dcf17ea2cf40e18f8883db2efc62b80250ace07b46e48c2707ba332c354863a83db159c1ed8cc1034211ec30e8203044a309c1ee8ccb0d52156c2578b3d07c6103c11a8087195e2c9c50888750f5a15145678d47106607b4406860708810f761ed8cc10b2e06841ee83e3081e3cb465788450f5e2c9a1eec23707b6330434381a1094e2d4c22d8caf19ea1c8c59343db8d7641d20c1c77f03050d2622e8f4e862f08ac3618e8b0149060e5df83491982165c591831719722c140c1822b156a2ae41ed8423006216bc78e8e910c1618f21edc3f50ace123c5a486ab199616f42f188490f2601a445f82a502a623fa1a4d09903050c5e0c186c31fb5))) (q (q (ReplayFast.packedGroup 6 0x9542e986710cde10bc0b48f07030206140dc837b19220b7416d82c3199a2dac42a8c7882d315ec06cc047004200f466380d9198205a45df802f044e2f940b48bbf044e0edc63f8b04876f05a45df822708760edc5fa83db07ba32e21edc183184e10ec2268caf1fa208fc1ed8b3c87bb28bc42287fd12ae2e621edc25b0d6e3b5c4b4837505550ede02f82550ba606c40c08d35007232bc8008957003a2d520b4c183184e180c21d820d02d22c1440c8bf5031e20645fa85c30306309c10686030b22364c59e825b009617042358cb90d22189442688511ae61ec468e8001003e39b45b58319207a32420b4c59108761ba43d987b510021e1c4ab8625195e1a442268cb881b3011c010803d02d22fd42e586b1198e10ec7718bbf0306309c301820d076e061c808818d160a0f7459e8043010e372c3e280d907b632ba06cc02301b10f763588db4876f3b8c5df8183184e08342ce85cb0d620edc59e88cf0f5a2cfc4258b05195e07541edc4150bed0ede7718bbf0d62096c1ed8c9106922c140ea83b68693006c78487b30f260d221edc1d3076f42f41564349807e3c920c1c24f0c2a05aa0b4c04700421ac401e8255037a028c1544047804200f4665804702d24444582818319820d245fa819b0b7a2c1421d845108aa32e465790010d0a1654086c10d12ad0d26010804702d20abe0d8822c83070084023908702d3011c665803d177e05a4660818317ea114422a81ed197232bc400868507da212485541ed8b2e10ec2288455197232bc0118fae8307332c0b48cc10b7a2efc2cb8047004200f421d8183184e114422a8cb9195e1a1401183ed07721fec4008827109226f42f18b3d03da2c8a0c1c2af008d05a65df8169008e332c010803d08761af42d28dd117ea060c3f4845108aa32e46578349160a13bc0ea86ff04d60aa48258257167a117446143498b46008c0c6803f07de3f3c79142af8042092454a426b87560aba0c1c021008e1af40b4860f1c31036669d8f3d000e12e406680d920ca2daa0b4c04704560082023c021007a331c023820302d2060c613820d1f7d060e2aa8203011a2ad455c824b025505a602382031996331c010803d08762c140b48183184e00bc7718cc10b2219ec1a48be504d50d267718cc11a6a11340d88cb917ea09861fa8e7683072c146638601004200f421d8d4317ea098466085910cf6066c1358ab51572060a130cc6d004105a658280470406332c6638601004200f421d8ab515722efc2ce820d184e09845fa818d02d2330433d826b030711340c18cb908c22cf20b4cccb0b8a06346638047041a309c1018601007a05a459e82451e4e1ee41db8caf089a32e433f8348876f1ff4663859d0c0210ec79e882509721bbc36c895f199905a6010803d15722ad40c1824d1af605a45844183849a02340c14169849a05a2130ccc7008e2efc1068c27011a167458282031996008401e843b156a2ae4124826119822c8c0c1826b960a156c6574261808e080c663820d184e0234010824903fa161c2c18ccb007a2ad455c885d037a2cf42fa86c919721244657818388a604aa023cccb198e1804010803d0876011c66085bd0cf63d2442688511a8e209c69d818304c22c1413583b7184e1fa46e78651167a116c02582570b810ede0e3908f043616d42db8ccd195e36140198b6a84d700a40e38ab51572350c0278c271b9e2cf484a82531fc601fc7a080f90a3237c2130c183199600f421d8f4910a234ec423884d1ae6008455a8ab912ae32bc1308bf5033628bc4178f27197208c43f48b3d0886112c10d8f0f0289098601081b1044e34d20c1cccb007a10ec7a488510f6221346a38d7300422efc3748b050306309c6e78b3d03da2fd40c7890083db094c0dd804b0b82124c7c44183807a10ec7a488510f622efc3748b05108e21346b9867b03062fd40c790ab1a3a3c9c42583e3003e2cf4657808d16d6012c7048e9683072efc3748b05004206ec1248deb02d708747724047808e3b8c0104047998e332c010803d008e2c140ea8bbf0b3a180421d816b184e060c59e8dcf0f921e1c8118625197219e40bc41838b3a012c7c490a507c6105465c8caf2046008c3ff83b882d72efc2ce860108762ad455c821d011a15540958231049a092459e8bf50b8a05ac65c867f2046117476a884c82d707543648178808f2efc2ce8ccb004200f40238c2702d62fd43f4803f031a1714378816c82d710ec42e8b3d1b9e1f243c38db6808f1674010803d08762ad455c821d008e2fd40c68f090f5a1ed46b987871e763c9c8118231167a32e40b4cd7b028a113c7874047804208740de824911723d9c0d18260804305a465c81831982011c0b5802103da00f462b869d087611541168caf030e06d42ca83ed17ea09ac2e18c270bc64454137c843108a35cc3fe816d00020ee20c1c3fb008f05ac0b48cb90042315c01e8bbf008e330434e8183040620e46fa8a4b08aa2a545fa8b3d195e08c4111c3ed13b5060e5df8c57008e33040d081691972008401e843b0305011e5df802102d6011c1018ff4808f00f40f6802102d6315c0238bf503121a942e5843b08aa32bc43a83e309a5011e2e581c3008d05ae01081ed007a05ac10190c9156a2ae441c845708923c3c6d1416b82d232e462b8ccb0d1a00840f6803d02d60fec6608223184e) (ReplayFast.packedGroup 6 0xf6e010803d0122095446c803f0aa2187462187bd0f26124410986010af62ed4230845b07b62c4a248ccb31772006c032841787c60fbc7b78ca887b7105c77e4255807e080c12a8c4d171e314400d8b3f0f6620043c98f4718963dbc1f1806484ab00fc2a8817b198632d45dd801b167e1ecc40087931e8e019465583e31edd05ee621823b21d9024601e8efd012231345c78c5118a62f6c12a820304b62c940bd8491189509566298c4d0cfe34ca048c021007a3bf404888d907ba096c2a886d31dfa05ec2fa83da82f700c46e440918042154401e86d304060244269825519862eec2fa817a84ab080c010803d0aa21b4c12a85f58382231a12ac0210aa200f43698efd0ab609540bd8f6f19662cdc67f8f588ab72c4c116c23d03db0974472417b8aa2006c12a859d167e3dbc3d983e30f2642840f64091840600842a88efd0122330c5dd8bf10b3a006c8148e1f038208b2048c021007a1b4c77e82030aa201045b98d3317dd0106046825f00aa374c0608f7f06da401c4fd403d80423bf4046803d00822e3c53f8c5114fa314c300867d0ab6024459282451f82116c4d3860705ce0b3c62a8d5f1879024653e8a7f1dfa02341318dc91ed604ac7d183810a9e0d9c42f4041812200f4440802102f6154402085f48c3b330c1098bba80831544440817b118e3bf404686790082116c20bc26307a9024601e803f00423bf4046855b11b2291420b8b8f18a229f4629801b0cfa18040488b251e4e09147e087bd08b61e4c4d380630212181e5a8813d027e3c3c8624091882e314462986010cfa29f446c8a451dfa02346e4809104c63dac0958fa306ce0e042a789fa81233724016800918a617c4048845b093a181c1188f6b1f460d9c1c0885e8c0f17146698f3a885310a47dc44178aa2105c2fac1650bea2cdc43e8cc30b8e3c9a2fbcc73059e2d922fac8d904262eec621823b0b8f35cc3e783a7051d105e77e808d1b920024016804108b602442f884171a0a12aa020c8d91dfa15ec66180410bfe098c0fe457b84262eec30080408123129c0488e028ab72204101817b171e3144629801b1eea167433e85018f6a1e1c1f8417b8406140434b820302f614066618bb91886006c6e18f7482f7080c0bd8bb31776166c3008c4307cb1ee4416862282f7080c148403d804200f40bd83e518a2314c33e899487cb00842a8817b007a26520bdc02102f623641ee88811dfa070412d83db0af62e3a1edc55107ca2ecc5dd8b13174e00741ed43e591b214041fd425b811a015412d43dd87ca2dca12dca6904be363c1bc80c082f700f40bd82030042096c5c78c5118a619f4699425b8aa2231a0bdc20302f6096c5ed8bef17e21a04269425b9102070412d8b8f17722eec34083dc84b72204010801b1eea1ed43c3855b04ab154400d825b0b4609540f6c1ed165905ee01e80211dfa02340bd8b8f17722eec5b986810382097c02a8dd3174e03041d1836d120d05ee101803d0042006c0bd8bdb17de2fc4340859d0b4b0e9c70f417b9102080c00d8f750f6a1e1c0108efd011a070412f80551ba603041b6817b0ab7312c6288c530b4619f41f8417b804205ec2a8c6970d16330a0bdc203004205ec06c8c8a82f734cc64680d9874627f201ec0211dfa03642ad8b8f17762dcc01e8551162608f412e85d11ece06047b58d5d002205ea01ec881176600745dd8b8f0cf23bf401e81c116262e9c1edc03b07b5156e06c88d90cf23bf41f285a50b8e09742ad85c99ed231022e3c02111b23bf42a883fb0a0216fe12e8f688b4b008446c86791dfa070401e83fb0a0215ee620855b8586369c61e45018076006c46c82131916330c1edc3a3047a0f6c14743fb964a084c59b43e597b6084c5f7403d9b92023412f8d8f07aa00f47d140d98cf2008410180d907ca0fec26944ef96622c9459c8b370b46409a269cbdb16e62fbc5f88b1908972cfc221cd7914c50fee77e825d07f62e3c5dd8b13082b08f445d43fb840619e40108f691102096c2d1884b0f6a1e1c1db825507e331446d28c5287cb080c77e902907c903661018679004203641f2cbdb16e62fbc148cb3f0f5e1f44114c3a7052103661018679110200840e080d904520f765c78bb317762e9c589801d14c600ec1edc7d30f223c92114c2030cf208a412d43b7967234cc59b425b803632a46428c4b0b3a07b2114c20310961ecc3c985a3003619e4114803b00c609540878c4084ab212c3d787d10b46006c5318e1f045b0e8c64642298036080c5968b2503db0e8c70f4169894e405442f40d980423bf4023c08d04be01546e985c1018200f67bf849d06da217a010c021008e03640b49111045216c45828c6d198200f40c3819b02be2fd40048f34807b008406c8169007a4444582843b08aa3b8c1168caf198206c40e290e3003a255c5fa8c910ff6200c01f85c31d5505a6023802101b200f45df8169030e07b4582881917ea063c7478cc0849f009408b41ed977e1824355805f031a2c8c68f8bf50b9621746808ed882d303640238021007a05a4582824f184e20645fa8bbf0456095459e8ff51982170c0f68fc319b9095611586090d56096c4a2907d06ea2fec31b4169977e036401e825517ea05a465c803f003610ec22a8caf0b460fbc714424f81b2011c010824f152909565df804701b2182401086ab007a)) (q (ReplayFast.packedGroup 6 0x2ac8234047808e024212dc0171dfa096c269c8d91b920094566821315fd096e0108551002e080c12d8bb9159a18042778b130b8e1b3c5db8721174e18dc5b98f2709a61ee22e3c23d05c6106c5b98f4f1c4e116c1d184a7174e3b4c0eb808089df096c52380210aa23bf427780910b8e2dca277c01704b62b340258bb90c02008404f82030aa23bf43678047083642945b98e9503ae171411d8ed3174e129c1d1845b051219443f787d684b7080c0108551002e3bf412d84ef0d9e188431c8655166e29845f746558c721674114863a8c8708ec11e8b188c77212c31d8643081e3aec6fe84ae8c872cc45308be88c772b6c57e8ee1158918e62de85c517d9188677e820309de188457f8cbb0e42322c31bc1bf118d1886046825d0b3a080c114884b1a3a007c472823d158a2cc4587804f081e3e7c75d460788b61932277c88109de181c3108b371952189e7938dc3109518862e288810b3a08a44258a611661181e5f48b19109608f43d787d1074e0a22277c88105c62be4562884b047a1ebc3e8828907460f3612e8f6915e1096e0108551002e3bf42ad825b15fe0f342778bef0b8f08ec2c9c263137d13be0258aab04063bf4046825f07b60b8c0628cbb08d2165c2c9854f027e12bc5b283e3081e007c79683d71ee90f3600b8aff0096080c01085511dfa1b3c0238881214a2fbc65481d70476212c64587af07461d1a12dc0211dfa005c27782631dfa15442ad80910b3a027c101825b0a9e04fc25783e3079a171c11d89be8b8f2fb42e38f2d0beb0f5c42543cd8b3a22045b082291ee9096e77e85510ab6024404f808d04b60f342e3823b12ee077431a8f110096031423485928b8f2fa456d840f07f728dc74a425b8b3a180404f82031102096c1fd45a58096032e5d6807c81230234065825f07b6015406284690b2614ac2a9854f01220ff44fd8f7f0eae17540c24593825e3c3c868455ba13e288a277c0210aa2005c77e86cf0ab6098c27742298c0208a22adc8810b3a1804101813f16c208a47ba44ef9102027c77e808d079a0fee57c86350836012c74a8e0903d10f362ce86010406096e42582298f6a1e1c3114047808e1b3a00bc01704521b4c12d843b171e31446298c4d0cfe1804148820314fa29fc77e808d079a0fec246c55502550fee1318efc879b31446298c4d0cfe095212dc01704b60ef630e83bb8146236212dc22907762ed45dc8601148e008477e80170aa2028c46c8a45011a1554095825b16e611841318b1284b715443698efd04b6156a1ddc2290042005c3698551014623641098cb3154e3bf4522808d0aaa04ac1dbc26304ab0fec72e8f588453005c21d844d04522e3c6288c531896167412a8c4f07e6123212ac2290042005c2278c5308762e3c62886010cfa0a4412a8b25089a312c2ce801b076e2f6c2e28f270f721ff441283bd0db21bbc25c895f18a90ede0108017089e08a421d8b8f18a2314c300867d0522080c53e8a7f076d09561018a7d14fe3bf40468254852316747828b3e845300842a88017089e113421d822911b2187414883cd17722ecc300859b07762dcc62184918f7220b431043bb889e291c1dd88d8879b008446c821307f608f41e68bef0b8e310a1e6c44f11b2084c55383bb948a0ede77e808d04ba04aa148c8d9148a3bf40468291148e0952148c8d9148a3bf40468213154e0956131812a8453008400b843b089a111422782290406154424842298406154477e808d04aa29245238bb9176618042cd8625109a1e1c6b987d71886298c5b982291625095610185511dfa023400d8f750f5a1ed43d78d730f0e1f446218a6309de00f45538aab17de08a61ed825f1e1e051c868403d8b3a409a00bc021007a08a477e8017171e314c628859d0036313c6e4802d00622d4462583f3149e21143fe82e707762bd462a401791b21b3c77e808d0aa2187412a8bb9176e164400b8b13047a099c5d98031074e190c14787d32056211c2c18a4f07c60f3200bcbb9176e16446e48017005a00c45a38bb307e63cb442188451ae61ff4621859307760f745de84b901563c2a12ac8d91dfa084c12a8cba84cf0fcc13342558b2e084c6e4802d00622d9465483f31e5a21144248f7b20b508a601e802104060edc2a882550452330c65a8cbd1776167459f83f500361ecc3da87af1c3e1e2c3c988290fa20e8c5f880650bc60a2c64680390b7608c41808184845300842a8820305222ee45db8bb50b220fd479688290fae08a2148c0210aa2080c1488cb3197615ee1fa85970dd20f5c796429184060a4401043db84be272a12ac021007a080c1db85510d9e017c12a816503ba231a1dbcb8f18a2314c62e8d3284ab080c01e80210aa209541db8cc3197a2eec2c883da876f15441db8bb9166e32ec5318d790dd10ede2a883b7176e2c4c53187d109a720b441e43b78aa22cfc3d787d114c60eda12ac0210aa2080c12a849199860a445dd43db8036169212ac0210aa2080c01e83db04aa32ec2cb86e90f6a20a4796871b07c60fcc6628ea719510f6e010803d0d9e3bf40468b7304be015449e80c108d229242a88efd025e0e9c483836721c2231c142cb6907f909561018d3281230a140be836d12fd00f60108efd011a00f4369809104aa236452283db189a314453e8c530cfe18042308b2504c604ac2a785691431) (ReplayFast.packedGroup 6 0x2e3c2ce8a7d14fe005c0c3825517b63b3c0c585c5189e31047118dad022e312c5ef8023087a189442688510afe34ec79e83b90dde0f8c6cf8c5484ab03640128efd011a011c53e8a7f171e005c0c3804f04aa01ec03f80151a1a313c28c8e0901aa03cc0d288f905fe3102114c0d9008e2e3c00b818704522f6c767818b189e3104852804b077908a602380d914fa29fc5c78017030e09541448c4f034a310206cc04715ce011c77e8b8f002e06345ed81a7189e068c2df8c40808f005c0c380210aa2011c1018a4501b208a414683dd1d9e06245db8a471dfa0b44369893085a302342aa844508363c3c5e1428d802e011c06c8229030e3bf40278025011a01ec116ce091d6d08a602f820309a63bf20cec2131975011e46c80a30042154400b818701b206745dc804716e63b3c0c88bb7174e388c5d9822d077a08a2116ce2317662ee402590a504531b4c2e38bb4808f008406c819d17762ee43008a471492154400b81871dfa09545db85bd03562e9c1448bb5008e2c4c11e845d0ca2209c3e783a70519011e046825f0e4a0f6c6f58046833b00842a88017030e3bf40d0819d031208a41688bed17c62fbc7118be9045a0ef6852841b00a202047698119094e3eec23c42d180423bf400b8551045206740d08025030e013c12a86cf197a2cd452c8aa319120a24658845d00fe33fc4914289809e00942334255802e061c77e85d104ba37a2114c189033a06840c38f8904522fb45f78e2308362fa4116c6d30b8e2faa114c0490e4a0c0464441ed83da2b340d68bb683db06840cf8afc81b3005c0208efd03da2b340d681a901b22eda0f6c01700823bf40d0819f033a0f3457e40d98b7e2e9a023c37904010106841819f03122b6a00bc0211dfa023400b804114fe314453e8c5315ce180433e80470406032c06c8c4d03da2c9423083dd04ba12320f6c203019629f453f81ed1df9036610180cb004a29f477e8445089e13ba065c0251b923bf2023c0410042005c57388d9008e1b4c62680a318a2314c33e8601171e032c592846117b603646278e230386312c21e898881b33144629859d077a312c06c88450e36293c62a83e31d4d03666288c530cfa167441683f0819719f42e38c4b1c460fec62783e31d11011e010801700822b9c0128c5118a619f43008b8f01b2011c59282290d9e313c065804f17b609147a7815708b60f8c25440cb8b3a37fc0658c4b07c618a4425422991020b8c625862717b503662ce843b089a18948388c4a808f005c0208ae7009600840128c5118a619f45c7859d1bfe312c280884a8083008477e8551008e1b4c02080d90c3a08b45238bb5045239747ac8b12845b036430e80211dfa011c36980410aa2084c5538cb304aa08a6522820303db023414440d98776010600b8efd0082080c2694041808e1b4c0108551002e3bf40208bb9159a00945dd8601176a0364589845d08c2246c4918b73087a33fc0278d3f176503662c988c7037e03645d340418042011c3698551002e01041f281ed198632d459c88c7123610f46558e23197a3b845f881bf0e4232320f6c021002e011c02083e50aa207b41148bef166e171453042298c8618042ce822d05a2388c31c82291a3a000414587d30f9e1e144138f230ca2117458c42d18c0215f45f48461166108b62ce822910963474652801f1c4616920f6c3e50da6154477e81ed045a2cda0f6c4911c4607b411e8b351b4e2ca42dd8d1d003e0b445878d11167516ee3da87871079156e704807a8923156c24881ed047a2cd41de8b30892316742488ca48ab7070c46343e58da6154477e808d0ab6012c1f28cc3196a16ec5f885c71956388c65e83fb07c6055c1188635018a3b146d483670c430e9c4fe43fb804a0fea2e3c43d123516ee46381bf191a03661d980d887cb3bf4369855107ca164e2c9823b17d6401c2b4892a8b4b32c45b18d110e3632da2bec59d092308a442543e58da6154431b8efd011a0f6c803802504be012c00a8d0d1e2223641d98da70fb204fc868838113fd08e60df83b28083011c0108551002e2bec57f8b0100822b1411e845d05161f4c3e787b10f2e347400080030161010600b80210aa2011c57d8aff160208e456d88d90da63bf40208afd077a2be404683db00aa027c00a88c703c6097c02a8da706021f640c28f9f1d690ef61f6857c80831b4c02042398b3a180411d82291a3a00041f28f22808f011c1de8021008e113421d8551002e3bf40468239040629142d28a4717722ecc2cd848d0b760974589860116e6124479345bb9dfa02345228203148e0a222d2c44f088a3bf41098aa715fe0094277ca45040602347878fb903fe23ac2c1858b027a349437b82ca8513098c246425b8b46008c1dc8e05215508e61dd8046812308ec791403da0e200f2023c0210aa2005c77e825b19862eec30e8b010b3a00940238b3901221b3c65e823917e228ec2e187b90f5e18ea11cc04f1bfe32ac42587b50f5e20a43e882390462032c1f185e30b761c840c28301191908e614483a304ba32340df8976812322041718cab17e2212c11c8400808f008400b825b16023bf4012861d11b22ab45dd8551008e2fc404885a507c6106c2078cbd195617d48554091802e096c580804b00423bf404680250d9e106c8528e950bce17b40eb8f991da60ecc0b48e0916ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda486c43a58cc6199405188d91dea041423783a50dae0f940db837507d50e9623780a311b2199477a8105074a0ecc05085630aaa1d4c475813d076a1692237c4dd076d0cae0a48021065640dc70543b5878e0112195c4dd10bd05260a48017076a0cac75786630cca0ecc1ba8a3507d7031c1f541338cca0dbc09983690aa619d400986f9056e343a099c6630cba19942b18132876f0edc48441339c2a387425a871302650fae1e688e683c3198c32e86650ac611bc71c8ff707aa2d14097838102b2078470e8b691dfe1be468743b5876a0cac0a4801700420fac281856b9da63dcc1d945039c160082235cd3b0b3d0fae5c286d708d63abc1f582d107f60f342e9894c87d700bc705855f0a9e341424e84df09c6139c1d98a3500ba34340a086110a060faa235c46b1c720db41d9802f0b82012c02b905306da129c6b6851906790f361e68b1f04662c62281c5810ced0ed601083b506550f3611a90ca876b43c470543a7958a08d457143a5954e0824033432b80420e9c4844149802e008477e8615011a05241958e0b0cca3bd41b48f00865718542af854f1a0a137c807861304ca40ac7878f0084532da437c414982923b4c11483410292153c3fc8ed3045202042af8efd011a18541d286650cc63bd4780861306f61ce409a8e370a8201041958a90874b05246fe8efd0c2a05bc36b849d04f23a1c132867684f33b4c2a782df173a04f406983a4845305242a78efd011a185411486650cc63bd478086130e7204d47ec8e488453052427c81490452153c3fc8ed31dfa05bc36b849d04f20774012807d1d02004410183cd093a09e4046861302de061c769854f0abe19e419d82ed076a150409a8dfd0cea08c41d389f5197e2fcc2e1856a879b2a8438d8aae876b153c769853f074b37f43f342798c2a174c4c942298a9e1fe47698f9d02df1abc80341499dfa023430a885f0ac619943318ef51e022e8c3098739026a2da4114816f02920e92114c90904f208a21d2c6d708f6217c7778efd0c2a199477a8f0106f6197433183a500f214640ee81851fd60ed449289291de62474281880e874b217c1bd833a82931ce42b1813516d2197404686150bda05220b7c7390ac604d45b4837b0cba1994046861518e2052671786f90291011e0148a5a802f05bc0238021002e0e9462783cd092d15fe38d8c5509f3341428786f8892f1c6c6b58c54879b313c628849721e2314c33e83cd09a5125e6288c530cfa0f741e6c71b18aa16d41e68fb281b3164c06c43a582de0e9424b8e670bf5125e0238017036e2f6c0e78ae7074a43c40c3854f02de31446298601004219f424b874109a5125e01f8a7d14fe0bbc81a823117fe088487a43a5808e05bc00b802118a62e140e683b31882314433e83a501b105be0b780170d9e2e140cbc1cd076505be36786d3008e31446298601004219f400b816f0946125c0cb83e5814635220cbc5550b56314c53e8187039e06dc5738bdb10be00fc3a08c0505de40d43ab8231048a2ffc27284f909ea38bc5928619018e04bc40b416f802e1b3c023802102de07340cb8ed30681065e2d581cd07d6008442f81970b5607342f28e1d11120ce20cbce630afd05be36785ab0da63144620816f094a3b4c2cd85f9010217445738bdb032e0f922cdc6d302de129462086cf0b5631440c381cf036e2b9c1f2cc5317b6171401f8d4d1896166c300867d005e273c5ff824102da1ee441688250db233dc1018c7d0dea1c7462a416f988205bc36785ab0da6217c1f285f90ba22f6c7988ae7032e1036114898087cb16ac2f2840d1c3a1d5c385871d18aa2ddc6fc86f482df1b3c3698c510be2314c300867d10be1d04602875711121c2c0b784a685df1714817416f98a606dc5ed81cf15ce061c81a8bff0b8a00fc620845b0c9a216c3c2816f05de30f41a582b8808f008402383e48b4b00bc051815a8b271dac72744eb89d614dc3ab457f93aa217a023c047002e1b3c2d580a31aa115f63ae89728aa306cc1d9450189c61394277c5d91db9134e4fe875f143d0f6e04983da8923045c1d944678126098c02943f193ea22a459d4047808e0fc401042d19da6399c0404047808e3cc400b4255991a322c5f18b2d190e180423040d9897a27da023c047002e008406c825505a22bf40ca8ada85a306b40c98bec84ab008400b804705a2036601789cf0aa2095413880cb01b225dc6c186ce81b300bc4e78255019609c42a880d90d9e239206cc02f139e154412a81cd01b20e8c065827108ce43c44d8446787662e8a1fdc9c11375095612a83f18d9e0f962a8893087bb3c7c50f43cd9d961c2c3ab425584aa00bc093425581120ecc12a43bd9a8e240212ac02f014a080c484855107462bc4646817b17c5011e0108551008e1b3c4984047802e00bc12a8046876f1dac49642d3961e2cec1698b2885a300bc12a428d851a2bf40d48c88851b06b40d58af084ab061c6c14047802e00842a8804704aa1b3c4634255808e2e12114c76b1321011e0db81b3008d03665968c8b0f023042065caef046e08d459c40478d9e15441d98620802f008477e8017030e011c5c780d9019609545ed8ecf189e08a462686d318a2314c33e8a7d14fe0234051848d076e2362114ca7d14fe028c16840cb808e08a462686d3004203640658203004a3144629867d0c02) (ReplayFast.packedGroup 6 0x42c427187e4850b36740bf870f21cd020e00b82a30042217c2758ba30542103404d809f04aa0304366827300a613740b48ac701060a1424d83ff0816031c097838708da14a421c81410b0634441e88873067e0ca42b08241134911b62b184fb15c238bc2d98817027e1e9a142c4a7079640742a98b5b027204bc07081408107008400b80c10d9a0a840b482a310be158c04185290a7614f4234846d0eae1fb425341699f12126c8044083802e0a8c010885f04aa2b8406086cd0542026c26e82850106366c0638cf916b6015c24d8ad30bb205a437c85b88107005c01080c10d9a0a8404d82a310be13742068ac70c7209545d184eb0ac6080c33c812f070e154409f85410ea2134c24d85c101061464280833f0b1e1584120816716fe3f4c571456197da2dcc0d28be289a718e4300885f0e82129c22d864d10b220b42694551825e05042a986f90f4d13767a583871429134e3008623107a16745db428589d604d41c08f7d00a618d406384e509ea11a440b8b5b027e3af212ac017043a008412a829d1ed607840104255849603047ee8025005a0874541816b054e3dac2c3885f1cbe3df40c28ebd0676077a060c6c90cf209546618cb3177203046108605050a0a94151829d11b22a0c79f8bef0482134c59b815508c1134e1518a83053a42246cd4285984218143648cb315562a9c33c828504620a5c14d8a8309a62fbc12b8b3708ba11847e0818b15fe322c012807f0812107412785cd09f5134e14d8f57092f0e1442f4285850a0a9c0de8496850b1b24659820305420a1424bcbef04822e8a142c85d0ba237a459b8aff0076117480c40c184aa2ee43648cb3198619e4046821d1fba2a0c0128aff076e0a9414e8d5d02d63dac5f785ff018206342308b3684ab1b241428255076e0a94151829d11b22a0c1e98e0b11120dd47b38d9b08de12162b488e284ab087412a829d07e307847b540c186ce030212ac28504960874364867902d63dac1538d7b026a061c0de81d310be158c3ab838116d2158406380ab04aa0c941f842858d92125c2f885eb0bca0a12237c46f17e22f5c1218b18850b134c70e885f05460a7446c8a83050a0fec0c0848502dd134e29f853b0a6214ac30b821d09a5125e7b7853b0d92382c60287390e6e2b5c1db82a3053a0dbc46c82851ece0f4c1f5847502de10f450287f10906245a237c46f14ee090459c448588de09041068bba88df308c1228b1e87d72ecc1068c1a87a730741068bb4850b2a0c29d852b0b820224060847109ee3eb20b7cb73041a2f5a0a4c29d10bd005e0b781330292008400b828508de172c1e98efd0c2a02342d2866b07d6028c1bf81fe87d7153c8598c4d0ade14542424285826605bc0a4801700420a141f5846f8afe313a1f5c5cb07a716ac1f542859dfa0a141e98c4e850b1c6c62a8dfd1d0e0a121e9c5cb050b09946f7416f826605bc0a48c4f0afe00820b7c01702de04ca0cbc90902b31d7c49a41338292008400b813302b20edc1b98285076e31441ee868f0b26313a0acc28502b2166c1e9415998a20a140ac83b7032e313c347871b18aa3f5461e836906ea0dbc47783b3066e0ac4449415987f62fec0ac83dd0d1e1a546278c4d0f7625a40db906c850b3bf41328284876b063457342859dfa0edc62884dd02b337bc1ee85cb0d1e313a099c021002e05640108017029204cc1f28285076a0f4e24b8c4e876b005c010813307ca2e14142c3d303c30da47054133802e008409981598cca382a099c149002e00841f28e0b08de1b5c09982850cf229f46288a7f087605645ff86030766113402281cb189612e4573801d163505662aa8659076a07ec39c8d02826711bc36b828518a2313c2c88e0b030e19e477783e302662ffc0ac8b251db615445ed41598cc60782099c659026605641b481fa88df382c1b4819707a50a1653f8efd07a6023477a813501462a3c1a8828487cb0edc01041e1a01207821e9cefd0c2a261a0f9c1f301fd0a0e1418189032a2eda141cb7303422fb20a4c017004205241e9856b07ca0dcc05188d9050624c21f2c3e50146028477a8efd08de43c40ad446f91b211bc49843e58ad60f941b983b687cb0edc0518ef51dfa24c41f285938b560ecc0e687ba8ad7028c05088d91c1615ac2cf90f10b26401c0af84950b0219b22b5ccfd0ce62fec24a886514dd08ce60e823317d50f4e1e98149002e15ac01045bb840607ea2b5c56b0b76166c2e345bb8be624c477e85bb07c917ce2b589310d2e1a7c1f28bb9196605e457f819f1fdd12f63b684bc8ad715ac2e3c3e5126115ae2e5856b0b5607342f98e670766036434b8c8b074612f44fc456b9dfa15ac1db85bb84ca16962a78efd0c2a172c68c89870eaa401c72484df1ce915ae1b984dd9dfa18541b4898689a702346bf81fe87a7052400b802107a613742c9859b07ca134c2b583dc8b3716ac3dd44dd87a6137446c85930b3643c42cfc4d305070a0c484459b87ba27ec1f290cf0765164e1328efc89bb0f4c132822f02b2382c87884d307ca172c1f5ce670be50f4e3398bfb1b220fac01783d302c111be13b8f6287a7382c7d9854f135643c443d84d30d2e0f4c66243eb9dfa37bc2e58e0b07ca134c87882d103da265a1f2c6970d3632ea1d2c56513b90cae07f8d1a8293005c0108149074a0caa1dac6590cca)) (q (ReplayFast.packedGroup 6 0x66615283b6818723240cc8041004a0a0c2cf83b7002e1244061828300823d146f3817904d6173c1da909f146229f4556847711c1030e7aa90a5018509ae6f385fb083a2f7a0ccc59f002e08ac0cc8e190b0e375a0ccc26b033108b604e822c8b3f0edc2cf80410506005c35d80c31c1617cc301c375128917ce00b83b70b3e010414186bb018617961e688e68187009413883711eaa02247c48fe3018610245ec85290a7a407c1d9459f802e0edc35e859e876b31345e78bea85070a0c5ed8ecf189d01061da804117b5132e36e8fb287a30f44042428d86d20dbc6bb40cb8196132a0d7c28d189e31040d78ae68b4b013c2d28e5a83db07b45c78ae7034e313a1d3c3a715cd17660db841b005234222e3c23d158916961998f408b27091430082ee8a772cfc01f8f5e8a07075c1d944dd980a1d5a25ecb3f07ae28ba249c01b1ec22cfa026c04d10cd12166d6811717bd0f361e6906c8907231445f88350906198c46143b580820ed45c743ff9a763612086c10d137d0f760c68b04847f08fc1ee43f189762d9a1f2c4ad1d8212ba1e8c5d5194607e212dc36f1e8108fe3ad8767143906063708d25028105c6341868f1985056e6088c8b041a2e9a00bc017004204ce3b3892c821b1d9c4dd4017802e24c206cc0d9097a1da44fc40c1818241bc5f140c1818206345ae8ba681832b340c58af0815b0c04169408380aa24f200bc0ad002e020c250813307ca0a74152802101821b3412d8f4c81830084056813307ca0a741528502815b005c09983e5054a028c050815b002e04cc1f2829d0042028c1f880170106128409983e5053a0a9401080a311b202741e980ad09a603040b88181021a05ba0c0c083002e04cc01080a311b20f9414e84a1090a0f4a0b8c63502e20372086c3ff031e14ea060c017014623640b780ad09a6170c26e808309420f4c1f1813307ca0a7404e86790846164c0a484470bc6210c6b9882f047e030442b8375018d0306010813307ca0a9441a40ad802e020c09986b10926128401080a311b20f4c1f2829d1c1612141ba80c708dd020e09983e5054a005c05080a302b6005c09983e5054a043414e80a30b4a020c7b583630181020e051809d11b202841528d09053a164c26980830d6e174c7a6826d07a606041b683d107ea171c46f890d015a22aa2e3c42f1e0d020e26982a50d9a113404183f3117e0eac16945a5804204cc1f282a5021a0a74281cf6704b70dbc705410d82660f9415280170142028c0ad813307ca0a741528021002e028c46c809d021a1ac435b818309a60f4c0b7825b1f1215a429d818f07fe238a12dc1490b260fd445f410d8a0604cc1f2829d054a008400b80a311b2027433c836906de3dac12d86c9089a04347c4846f12f2167e1d5819884b7028c46c83d302de15a446288e302ce23b2086c43b0b2604342cf848d14be292454e825b1545167e52e8a4715362a8412dc3f304b5043621d8149021a164a2b0c56516b50436269816f010613742e183f3021906662b081991912062c5db459b87122d6a2c9ca2514461234205457f97760834611456b91ba22421f5c0550b81020e1f58ca8802f005c04183e50ab70a941518d568aa3154465383f515f115461f683ef15f9020e010801701060f9414e82a3054a2a0c79c82a311b21adc0c183d3054a1ac429d88d90306134c1d581988a7715a446244dd8b22165c5dc44d389a632ea11fc16f07a2207c1ff823f0b2e2b8c1fa8b4e88172b3457f820d15c50b161618b9f058a2d1a161c2c305b62d5a1ffcb7f16e608fc5894199833215821e9c3d319650b4e1698bb7159a06bc5d342d385a6068c0d28afc85a732240d38af0856732f460f82431669095656986fa833306640c78ba682bf05fc0be85810012057a041c083002e089c0178255054a056a12ac083005e005c11380a501123f7400b82270042095415381b108de2e8a12ac01703df089c017829b02b505c602580270ab505261ff8a7081fb2da437e40c182fa05fc0078d5a810b1d5c7be8fa48107008400b80c10cf209540418231052e0a6c14e88d9150605243a0838506fe095c1e8825102de03f40218025014a01fc009808507c6102c26985910b86276c5dd8b7f0c02193c42d88590f0a20fc3e181710db207bc15982bf173d03f620680fd05a605be0b78bee89a72edc1068c1e881732ec5dc89db17dd0ffe07e82d3831e066c566408384aa008400b808307ca0a9406086cd15060b4c70584eb06de05f423783ff06ea102c012807b0832101c0528d0d011e0eac236813f1bb6205a236c1411cb2304a205ca8306de05f41d588bb0ac203f40cc819b15e10ffe152836f02fa11bc06083ab1f0e1b34253837507fe12fc09086470df21d5c873802d079616e443843ff911e03f42f089b287a30a1459b42d3950602246cd80a506da04bc006802d0282154c1d583670df20adc57442859626083458f408384aa008400b80c10d9a0a8c1508083198632ec5dc8c21081a2e8c0d3824315fe05a459b40fd976e2bf40c68bec8107026c04f801705420a8c12a802101821b3442f8ba3010611bc14284a701fa13ac2b1801704e605fc0be89990b021624387801100b2403428c86f51efa0cfc15f89c506520b4c4d28243191903f62758563070e1c4407e87e50a322d6a142c4eb0ac60a14444871101fa) (ReplayFast.packedGroup 6 0x11c42a7849109c21d646fe8e490aea399c168901b11921be4779893112263e9c58344e188e213762b3886888e311c4061849186662282241c8a108e3106449640c391e211c424180c301de37f43ac8fb102fe23ec3f189348187030c49b84711bfa1d647d880c302fe2502241c92d0832030c450447181863a12236c4191141030e061887315a6383407285b30146027c750840d9d863432061d085081a030c219c8f1116a3274494440d82fe23ea135c26b0aad0f460fd8cc085f7239c17d88f082ff0d8c0bf83d1210a0cf20bfc40d125905f60bf817d0b1236aa206c36506ce0d8c2064419829e22d2206c8f103c20da445a83d111920c4c19e89ad0a12239c1f5cef311e6365417d43d1a0ce07841b388b5066e3f2c01a80a314190f3615d8b9c874f2a5422c431180223602183c2f512690bde3ae89e085eb39fc47d42d39fc232420afc4e102bd09863428260858710cc8454289837e0a220abc18f02ad0ace0158dfe84fb1d8c13e42af85aa0b0a133c1ad04cd0a362c88a4e83eb1cf40fa408384be020a141c25307d5011e0da8046849f0744127425b969a1e9211cc19b0f1508d65ea8b6e8467063484e422b86420bd210fc8f1126a0bdc473400b8016315a0fdc759001506f62aa8812835f174c36a41999142054c484415f89be04ac7d28d2281c31d8c4ef40d992ba1d6c4ad400f81f20cd4092400993ce003c004804b0655032e28b8eac815b160c3d440a5820204e40a54095829a22da047c14d1169014e44c888c8043165c31486e8802f0084005c017011e002c0298253014a06ec40c8de91e82175c06582ad0d8602541c3885e812b094c0638a15012a11c2052c08f0016014c129885d014a032c06c8f4b015a103206cc01700a60364065800b011e094c02a82a110be366c1c381850b02175c36186ab04a60fac2908e8d0c79036606c80cb8016005c029808f04a6032c35586c3054a0a8c84a8f4b0b02161c2eb863d0dfe0db406340cb811e002c029825301963d2c1b7823e8197023c005805304a6015400b829f047e2aec1b78184814b023c02982af002d014e047800b00aa014c13680e101963cfc05280d902d21b52070c08f0016014c02a80cb1e7e3d2c0708301035e1032070c08f0016014c052ca210765014e047800b00aa032c02981c3037e0ecc0cc80250112402442f85590cc6005474a81311c1211b2029c0cb011e002c02a8017014a06f407080891b3617042b2885f0702198c27583871ba6061477486d50baa294c02981471ac214ac5af814081c306f405280cb011e002c02a80170112366c0af81c10662011467981850daa162422880eb03f6005407086e483f700340168b90837b0364047800b00aa032c2e08d9b014a005c0af8331030a175c67985210dc5057e1b68836821b15441e640cb801609a4047400b811e005c241810d009e002c0dd881922223d0479f80cb054e087c2068ba308320acc0d283010621032e086808f0906002c0dd8f411bd6005c888825b047e0fec41a82a303f6013c0dd8f3f1032106415985a5034a0c42005c10d0906023c0af8de91e82174c2eb81bd1746217c06584eb1efe37dc53d800a837b023c086848302be37a42e98f41002e0dbc11a415f82be0eda0ccc1bf0465057e0868239011d043600b8483021a06640478dd1037a382c46483b705460dbc1d5815f05a5066600b8483033208d4086808f076e08ac473423585060fea115c28d019506660868483011e06647a641bd84560aa20ccce0b06de0eda086c23503320c1c0478235037206f4241810d047e036414f836f06d20f44159872106210c1e11a80170d56030a11ac483002e2a5411a80cb11cd08d62418017152a023c2e980c30d4a1aa41db88e7074e08d41d98331030a016c3ea842318ea0fcc4894235846a313a182c305060d120e1db83731c1511be501892a88332eec589824316fd101e3e788270ca50e4e00e8fc4846b2cd411a8c1e85072a54065423387660362047ce0b011e030c3318665080e402400b86a90d4a170402b87d508460e4c35580a505062a544bc84830465101e705808f0186199400b86ab152a17921c9c6a50d56101a119c233189907ce1c981f30719101e3bf81dc879b32c457d838f87e63292112c14b16b504ce097838e811f005c1128017011e04cc0468e1106fe3ff21dac60f1c5e3df46d042b78aaa0442007c00f1dcd0896112808e84d7003415b41fb86c60dac0fd41d9811a38ca099c85f002e393404740c3826624c2052c77f002d023e00b877f011e382c1358017014a0dcc061844908a204341e680890b3d030e1358e0b014a0dcc04784eb0ac6030c00b810d079a0ecc1ba8045128a3f9c3d086e50aa604f46b340a581b2023e1358e0b002e030c047862b0c5e11441da86d4811f09ac70583b706e6005c06181d908de076c02283370c061b5401284eb0ac6023c3168631014a101c71784ee814b129c03e80511c5e439a047c025014a2a0c7408d0d011e37fc2a9841913da150455e8eca88df076413583b70a06030a0ecc26b1c160edc1b98017018607743d085e50112076431683b59c5e13720ecc0a5005a00940ec87a1008a18f46ef86e484d70ed4135801704560aac248846f01123f6c22484510b3f0dd47c2446f876a09ac237810c892309ac11f43b581860a6406c826b8186))) (q (q (ReplayFast.packedGroup 6 0x80c175463184063762316c2031b9118a61018fd68c4f080c7cd462384063d92310c2031eb518761018d488c27080c77a4603840639ca2f9c2031c41179610189c28bbf080c74045d5840639aa2e7c2031b1d16961018dc48b3f080c698457d8406349a2b5c2031a2915761018ce682c7080c0b1422184422362113c22711b1027e04f88d88437086c46c421d843a23620aec20302b90a9e10182a68553080c15441f9840607e2155c2030555156631688d885430a8446c4297852e23622abc63311b11496101863c83ff080c0ff41fd840607f2095c20302550a4e14988d883e307c446c452183f63242084c025005a2bfc0848b648a2307ec61343c78e9e2cf2102c067078e081c1028a46878f29f41058a3e82c3108c250877c81a307140e681cb008a0eb41018435002e05841e382031386034467390cd0a420c84640871b041e318a0b0c203086a005c1ae8861040e08542a981610a22278c1e380d119ce43342928c2907e62b922a3c02d027a36fc748453b848615aa295cc8b0e3e32ea290c5250a42316a292c207042a30ba20cc4190a4a083c730902d188114966048bfd0e3e300a290c20f18050ef66b983bc8a0f02342468a828a07160c17b44fd83f6331a277c13f1ffd13862a88afa89bb177c2f08a0889ab081c668441998b6106462243fb87f62f141058c2e87f7085c1078b8282ff05fc1fd81a5034e2bda1fdce47176106761fd8bb7033a313a1fdc3fb0422085c62d43fb978a08545c942f781462dc20b3c3fb02ce0bdc4ec44918146355a247c9751fb10a7e051829f11b1122e803885e890f162c2c280a30c7910e608280a308722362238c35f130111be11381b102b911b600d818d0a750fde1ae889281fb160c2c580fc858b25c430f896a845f11bc1fb822f090e2462117c3f7122d030e06182c4820b08bc08288d888730ebc17a409b81362362219cedf1981106638f8c6287370e6c1ce83a119150e6e628839b1889104e2838c0c881b085c5cd432186423f7c605820f18c9100e1ce8c46868b10c46b2845885630c5415883590de6394c1a285e887fb1ce409a856306ae0dfc82743eb9d8608b21e3c02f1aaa0f1c49343c58e0238d2116c0a104590f0e31f844d068d0cc610a8209183e309438f8c1086433f7c103821518710c7e201841309f50c1e45a8e2b0cc624c217ad03105ea2f441078b8a85eb082c10b8c3885af021c3cf42af80fe390a151c20f16210a7e7b58104852b024c6bd8d150a8109ae3b08c40843f04141c28f6a82c3218450b40ef891e122a061c0a9055e0b5c1608b428147030c07780a31fe20dbc28f80ef06da22d40518567109d04e628b821f1c1103c67dd84728147028c0b0826a814703bc1b680a321ae0dbc1b1846d1c7604e4078891d126a244c14a88fa8273030c05180ef06c60dbc1b690d701f238ec28c812501ae0c1c40e8138852b122443f416186de03ba09cc92d1c8224a2077c8f1018603bc7f8813906ea147c077813902c20dd449a836713be23ea0b0ce13114104e606180ef1fe20a7c3ac8ed31cce0ecc09c82951142147c48988e706d2058214fc4dd01dd05860c3831f00c2059c0408ad91aee41a47a58ac28273030c85b83b281df04e40b0836706ea03ba135c0c30eb236cc11f4161925a1064450813981860a8c09c829f07661d64135816105ea276450989e9143a392c7188e5285eb09ac061829f07661d642848ef3126a23c417a8e311d8d09ae051852482c30dd40618139053e0ecc3ac82a3064104e606180a3078a04e415186f9044e0ba209cc2a3018604e41b880a3078a0cc209cc0c30546027c4a380a3078a1be41e18395025e3acc07a808905d20584135858312ea0fac0908129027e037c09c854087d7012c7048136878b191c13dc27b1c190f0e1ba833187661d64190c43311f50a8e06180a3135a0a8c1fe8759125a24a4478891d0e0622cc06b8ebf12250a8e1b28367135a0cc41518369047e0c82198c0c306ca0d9c4d683b306d21d64190c8c9125a22d447888e7064214241f542fb9b1a0802174cb9d1b9a0b7a115c0711f99087e036907282ff2f2c64d81a3161504e609c843881e3151449440c3818603c41ba836d02fe087c19b82fb01df228447d88f101de24d470587e2843f030c078836d02fe0cf41b6907f21120dd449688fb119223c4158822b0fbe221418340f181e2030c0bf82e911920cc419b82fb0786259449b896f12c615f410f43c39f9624b217dc77520050ba617488b501861dc4801892d066e3f2a174c8c901e322d42ae80f1030e030c49a870105f61d64705854f201e033c83f90371c920b446fe89251226228448e84fd14ca3aec03080ed144e0ba217dc17f11f6253c47883330146228448e814f006903c645a80c305460dcc1b7817f0ee20bec47888fb0fc21f6c3d5886b01e238ac3978e83125a244c0a784d50786228213dc0e5078a103210fc9df12e5030e23880c3043e0dd411f421f9262030c13d80a306da05fc248837506e2138428684ef11ee33ac4188e0f043d13be4e989e513be283a270c9591292254444e895d0a8e21fa248c36d06260cdc4dc83751322262c4c788f30fd509ee061818706da0cf44dc90891d660dd41d683ab06e21be47a5823f092209ec498449198ce2f840b389d688e3030c842836d20ce0cf2061c0c30662) (ReplayFast.packedGroup 6 0x3bdc09a86ef07ee2eec5d98b610a091a162d687250145199e1d780a3058a1c1488484511392115431e860b0d4e1a8c33d8205147a080c34e8667068e1f746788ef70d0a227a34ec0a32212115435184cd0ccd1a1634e8685180e314c1058b968e27154445f4705875e028c1028a3d058a0eb4373c0a305be2e7409f82030dce4112377c1871dee0fdc0f68ecf1cb6013c11a46e5a08a2e72351c45722110b161d78104829f0b14840814f0d451b5629f8e0d0df112c625584b08d6712543c4863f0fe519ae71588b48cbf0fcc4ab801d19f5195634287308c6f1a943a1455b8b063622117c47b045e33fc0774543a16a2312261c60f1bc50a8e32d854080bb138c273805c850b2c541428217054512c611783d387a612c41078217170112c6615820b17810ec6564820f15a10a8e1518b1486271be45ce407780d6028c03b80ed06260ec4884815b0c5a153c018802d068e04442a1431380ee01ac05184c30a9e341473390070962138c254831302b5130e1d580ec8627028c26182f704ca098c7fc40ed80d6028c88481050c5a02342a78031005a15241a3811103fe162c0558d25059501de03580a3062603b42a79109020a0bdc31684c30b06161c2ed836b04ba01dc49d40ed875e03b22a1c6e30b1602ac39d44d3986a330c1058bcc89871a0c09a854882bf1a0c0af40ed81da12c6051806b22110fee12b8d9a81db01ac05180ed0532399c2fd824b02bf0d3c39082f481db057c07643f98c8e3c3c2f4415f8146153c0af8d0481db01ac05182f50e421c747338ed31bfa0d3c0768ecd02472c841078217171103b605185df1d76102c08780ed024632a2076d081014501ae051838f0eea01ac1d9829d0a9e341480386c90d8603b40af815b08721c841a7c3fb09a5057e2a4834f02bd03b63ba80cf80d6156c1d9406b871e1dd4067905d008a0fe4359907f0a86401c23d89291192244c2b3891d0bc212c44508925116a018403580ed006a1c5c2614631886a028a169c2d31fc2322438d8c8e8bd3191c32a8ddd03f1004e009800d21d5176e012802d024115660518631053d117e3b2845e8a97012c4f34209840a1dfc1044549828200b431645058d0a1bba1e2c75f0789138615086d489bb061c7d344cb89ba2612260cef90209128e00e86e485870b0c051448f8dce1d720fac55903e9121632f80a288570654382440383ae12120bbc75f00a5048e282892880a7048c0bb812300a60534091838f00a610ac45687011f79014e2158ed3071e159c02941238ace1d640918035017622d2175c403191d048e1c7891c820314e409980f9001e048c092802500fe0c0c43740bb817610ac3b783f9121207ac06b838f1252247449a85490f4502ee215876f07f207ac016854f1cca0e3c2af850f0c7e127435f86cb05d643ac7cf832b01ce02ec0808637020a132c2a5410189661c4c08042eb813602341758104885737f44948e6512260e3c48e854f1c92139c68d80a703d62a2c06b8ab110362044215892487f3153c1c780a30eea0fe4335438fa06e24243c3808f0f161e1c26083bb0a9a128c0f58e650c7e27341af802d020e0024097850d065a0e5c0cb838f06f20df447889f31de617a21c7c91311f6123c399872b0bb613842a8838e8f17130449a4787a06e130443688a0891f111c24783ce8413019c1048207041e2a02104ca7d04122a9a3c0c06f004a00523b6c6e30b3e160c52047678d82401a0d7c5d1035d1d8e7fb87368ec341ac44a415b82b61d845be821718291d86105820f17551d761aa909a8eb724243aac35b11f51d463a88a3f149a085452347518ea2084410b8a808ea32a9c1098a7c841b41240338aa7041a291a37fc6470dfe3eaa188ccff062221023a4cf9f19311d1e3a487510e8e2b2a3a8c213042a2b323a4caeb15a2084457f4747842e2b9a37dc1631f921bea3a2c605010e29b239bc08900aa0052398c01d0ddd1ca66ef81fc8e4b377c29247238f623472386c5a7218d1c1e373873e82fb0c240be44c59c5e3df21d2c4c50df1038e0718e0910de25b20f9c56517b9009e013807a83330664496414b860209c2073c0e709663e7c19580570749040609785651b522da4870814b020207ca375c6eb10e60b220cdc5910b86066c2f147038c2a07fa37fc61503f9034605180d107651bee2d586d08de7444c22c46f183f62ad2377c59507da16f471246e58b2a0fcc11c454788a2401a101c2030a8d1b8e10190cc8a0f080c28346dd840637021fec20307f90a561018294843f080c10f46d79116236236ad04111b1028e05188d88d77080c74e415f8406057a354c2031a9d1a9e1018aba8d4b080c5414085840602120ecc20303b107ce0f988d88587080c16146a38406286234fc2031ba91236101848c8853080c21441f583ea236221ac20308691a6e60088d88d33080c85f4697840631f234ac2031aa91a4e1018d028d23080c860468f8406385a232c20308c91a0e1018f6a8d03080c83c467f840629aa33ec20314d119ee10186a68bfb080c2fe4033840600ca1eac20307a919de10188ea8ceb080c4e8467184062b72336c2031b7119ae1018fac8ccf080c82f465f840640aa32ec20320a1196e1018fb88cab080c7d2414584060512323c2031af5190e10189548c7b080c73c463b934a236231bc9a111b118ce101872885d7)) (q (ReplayFast.packedGroup 6 0xb4c05f8385076a102c07c82490d861af40308297053a0a6c1998d451b0e108c42f817f05b222fc18c835f0aa10cce42f85251bbe0bf458e42d3817e0e141da82490d861af40308297053a0a6c2d685af10be2c7417e842302fe11c487c40bf876a0a7414d80be84930ed414e829b049202fe05f85850b5a0ba2124c47f08160a6c14b83b504921af414e837709160b4c199835d06be05544be448b81ca1be223fc3b50816092414b82df01521b8423f801306ee34e223fc5ad08ae115426686f48493102c030829d023209241c282fd10be2d2a124c3b5052e02fc12485850c5e16b41bf847e876b0184125829705ea0a7424b806104960a5c17a81fb053a0ed4124447f802610da1b7c29b06de0c62237c3d3069e0fd444b8153121d102e14e8061081609241c18b5a88170a742cd8061853a116423780610eb2014e05d88a11212014c49988b680c311bc14d8297071e11643528e5b0a9e0a743fc90070d86092c1d8876102ee018448a43b188160ec410b820b15c901864658061114111be14b8459053a0a6c1c2833f0652092c0ad86c30ecd116672a86cb1da510de15f82ca884f28045868ccf0cbe336a1e6c20f18761c7c61942e986720b141e6429f8de2295410b8abe84930a5c14e829b04960ba4124829f086e1b2c2138ed3065110de14e829b086e39541944437852e0a6c213cd6f02b50a7e12582e904920a5c14d829d0ef2217c0c28ca0849302fc14b829d0d821b0c2d8829f200e217c124852085d30a7486e42239bbe0ce417440bf844611bc24587590d6a1b2c05f824b04ae0a5c14d815d07a6057c72a829d086e00941888426886f0a5c14d815d1caa057c352829d08b226a423b84371c8511661e98427a1ae1fdc23f8924817f11bc24586cb1caa12541bf848b08de1b2c72a8495044602fc218824b15c1108659a8b1916262ce40c782ee817f11bc24586cb1caa125411180bf002208b205fc29705360574371820d1c5e027405085630d961b1c35a801501ee02fc21084590a32109a22cc0a1079e144c3fa4421802a1e040268513079d02fe00a80bf052e0f4c10685550ac61164210853d04a2095c1428501009a046c0a04501852e0a7414d85010eaa0c64481845d158d14060a48712892b122c14e87788917122c2378ed3053a0eda245c29704460a6c0ae824b05e9088e14e829b067211bc14f86bd0d820a5c14e829b02ba088c245852104920ed442f448b8d861b0450d446f853a0a6c194833f08de1b04361848b200e1482245c29705360a74194833f02ba125423782230d861b04124848b076b0dfc3ad42499832082c5d84223852e0a6c0ae86c30d561b0414e82310cf2093412483b50c1e14941c7845510be324c64a8b2f17ce326c1118bb088df0a6c2378296892b0a5c14d86bd08df092c0ae815a86df23140a888a2864f07ec5da86cb177d0c6614e829b11790aee2bf84d2853f0a7414d8185864a0c9c18c897a82bf095c75940c38c6e028a02ec0c307560172061c0c302be02141b48373053d057e01782ba818701741d5805d0146030c318802f008a16a2061c583010a0bdc082405d8ae201742c180c3010a0dcc0c280a302b616141b4815f0b4e1cea0c2c05d06de02142c180c306d216ac2da80a30afa0612166c2d301d2083c4d18c310e3a30ca0c2c0a305a603a4635820f059a0b0460b40c386d2028c1b985ba810b151c08a405d80d60ecc061854d010a01742378ee30a02392202ec75300b903a60748ca1193e1c6c64b40e981d2338438f8cd681d31c8438e8cd480bb030c04280a30ce203a42a683750ac60dcc724857505523b5c0d8805d005e343433b408581861534042837501460dcc2ba849508a2031c33582848187341426f84e70a2a145c28780c30c06028c1b9836f200e158c25486a50bbe0aa43348185181e077a301c3690eae0dbc39a86f505d1030e0618d04810b0da4051860306e60212061c4df0146158c2378ee3005e1404875854f0ea633a2054c0c30151182626085ef8c2a1824082457189ca3412243c04d1a190f167c083c4832f04a43a0819682531d04705806b0a3d03a6113910f090e04a401784b3096e03a475845278ae22d6a243c227038a149c29c803302811096115801487ef0fdc88983f709660eec29143f79d6200bc25984b709d213b426f80e907ee01e439681cd08490fde25984b7005e03a427484df1ade35b404d85ee86db295452b854086672ea41998bd30e422f22199c71f0e3a2f2a162c2df01a62e7215dc1630145045616283ab0229059e00b882b0145045615d80a3022a04743ba9108823b00b405180132171045616283ad058a1dfc15d802d014618b41998205147a1a9441c801706ba0db419b8115023a23e411a816711f50db61b6836709050db615d80a3027e04f4243877f005a18b400b820521d628f46748d6507ee0dd439f433381460db419980eb002e0d8c1fb466794aa0844543416786d2059c41a42bb81460b143bf80130dba19d416582fd0575059e1b2836302cd0b163bf80a30dba1a1413bc6e505bd09d613a8277120d096e7e486f281d71c1416280eb04b50b1637c870484b70ebc05182c50e0a081451e825b0b5a36f47658dbf0db9096e1d780a3058a199c35f89c90d721dd438285ad0cf6081451e852d0a7e080c342843b08aa18ac2668ded04b6) (ReplayFast.packedGroup 6 0x17a20aec2fd0696056e15f858b03fd047630c84ee8207018428e40ff81fe2dd206ec02515250366027903881a3090c6e7845d2126194a067c44d006218b2061c197126902661c7801280e7026c7cf8072808b16b4261403381c63b4c01980a301320d74022833d06c623ea022c0cf01a100ce01980e31bfa011418980e31bfa01142a782d70dc20342019c0a30066362204cc0e31bfa00cc0518d89010a026406780d1008a01dc1c780c281a3028c0198d8901c609e2067c0e309f1030e0518cfd0bf6132c1a74099811a12140718dfd01461be40198d890b1609dc1d580e31bfa00cc05183b3008a05740428105011a12142c385ef01321b3c36980b5894a17e204cc5ef014624c426d819d19be05c462b408581c60212019c0e30146026421a80c30066011402e80b5126216d42d885ab0b0616041d982990cde3bcc66c40c38132033c01780c2819f017404c80a3086a16142a6907b1c92139401782d703d604446b78eb701a201140818299072902d60678099813204542c08585016a038c2a680a303de15d204cc0e301b237f42a7858515be0b5c7cb86f90b7202641c7811d059503666fe854f0ae613442ba409981c637f42b98adf00ba028c2af85fb008a0ecc04c81d50872056c1d8810f01b102d65d28114815b038c3bc404d804a038c0ec8555016a3adc0a080dd0a7214cc09a8da30dc6161c2c580ad16b6362c1e1876d0ada01343a683030e2902b6012808d03b2155405a8141026a038c41d86e301ba2d6c1c78d8b010202b43138f9c816b038c09e8185016908262cf82a2830b04040e881bb03b2155441d824b06960d4415584f10c660e3c11240b5804a023409e81d90aaa038c05a818504121d44076820704c6167c195834b04922d6a104c62301c602d4012813d03b209ac6c58209138a01f2124c38f0aaa02341038249088a42ba135c1d901c609ac112c4ed213e0892135c555011a123413282070b3e11141bf877a840f3c3c15140b5827a07642aa844908a2368c54a835106fa02d2076ca450ea2123205acfd90a4d02662c18485012e026405183f91e1e15041b98974816702cc00280b481c70eb407140eb8052190a071c20701c603ac01480a30a06058a075c207075e03ac17b86190c2e028c3a88a45059213bc05440e3840e03ac1d7833101461d4452280e3005a18b409f813d0586150430b82f681c7038c19882c901da02a44e3804481db0cc4164820705960b0405140e3875e038c103833106e20d9c2ac40e3875a081c07583af0662028c17b80e30eea24c426d819d01da362c7d340e3875e03ac1988207011a0bdc30b861901c6028c3a3888f04d60d1410b8215171a043c45040e381461d445228121097e04fc09e8fd901c50d161a2819f21850d1662281a317290cce051867f06c6173a198c0a3040e156c17b43198d8a12b2185c155009608b2103c3af075a03ac0518105005e190c202820684b7314465d86871985081e20c82070662135429542098c7e113434b42079cc208541038c3681d7393408a84510892115c22a83af014602840758565025e08241b3825b068a36fc1d683751fda1b9a075ce4d0efe03aa175c0551b350b966d183551b7d0b2616481150aaa0b24726811508a2115417283af014628f40758205068a0d9c1ba87071b7d0b9605182d9025e03aa16cc53f0a6614e4296835308c90b5e692814101a61f9a16ac7390cb50b4e17282e717710b261d7810506960b22135c26b03521202164c3af020a028c2ac86e30b160dac15c42c19bbe1b8a153c08303b90a760e88100853700741f9803f1be6391202ec77300b9016e27d805b06fe250a14bc6c7099d094617e8f28830315540c042118422084c10a8bba8423330c1088bcc84930ff431441858abe158209cc37f1b450406153806121c900d67698e55022626bc521838f08b21afc24e8f8b020204e40c286f9006a3abc5ce824915322abc16a8a50830b145c2a7855f02823e5472c81210bb6121a09cc1010a2e153c2af85db027205047ca8e59090e048209cc035135e0e3c5218f8b0df211640808139191e31541d08908827300d44d7838f14863e2c37c8459020204e4484839905d504e601a89af071e290c7c586f908b23b4c72a86bf0202145c2af8c63150a3024623820f0582026c61f813901c60c2c0c24101935e0e3c5218f8b08b21be401a82970202037c8328aed04a22c0a080ca430a2e044c2a7855f0202050214bc9af071e290c7c58ebb1caa3b4c36284590df200d414d8297053a0fcc1288c5e853b094462c4297935e290c0898296853700d44d7838f14863e2c37c8ebb1caa3b4c3628113195a32fc1f98297921205dc48a4251873a242201ac9af071e290c7c580bb1da61d64089856713ea0b240bb8035123d09262a7855f020a04f44d3848f0a8107be228910882ff26b45ad407380e6050203dcf5500f501860f7806082bf2cdc21e8b30817302e44204155805e1aea05fc4d30576083c10b8b8680c302fc360824b052e0a7414d8061067206140ad406184a202fc360829704961b2c1e986b50816018414e815f04ae0ddc142836f02aa1d6c15d8b7316fe0b5c5dc40bf817e0e141da82490d861aac35e824b00c20a5c14e829b02fe10ec22a885f084610cc1698b23160a2efc6658caf1972006c28242d386be11c42f089ee82ff)))) (q (q (q (ReplayFast.packedGroup 6 0x5c43448cc7031617447a98fb5081210741828de515e5062e59b8aa715562fbc793818b1916093c6d682970b9a39420b8cb3708ba08746108dcf0f921fbc12186050c82033432885c517de0eec7518035045d02c6320800715fe03341398b3717722a945548101053a02c40c381bb03aa322c659904d17de32ec23082450bfe18144ed8c210432142c38c83e902d61b8c3e5878300c20bc41bb88ee819b0ebc1358cc703aa0a9465d8171126102c60038aff166e2ee43108101053a32ec0c381bb1916165c2de8bef1e4e1ee43e180af03b2004c61086050e8a0d0c41286d9057a27c2057cc8b17722a9c555844515e60b6c4f88b6501a61b8415e834d09dd001e02f825115fe2ee400d8b370076190413780af04f20404003824b0556197436381de800f061c5dc801b166e00ec610828f0876001c22d845d19661b2c22684ad19520f8c2d18e28800f090c04381871772006c01d821f01622fbc3cd87990372001c3e18c8b019a0a4a147cb371842090c04381870076004c147821f01622fbc3cc81b90f86322c149c74513e22bcc1a18d38851f116c22e84b10d9632ca13cc21d0776308480c845b08ba32cc36584aa815f1d6401d8567006a228413c8101043a0eec61080870486373c3e3879d015e050c0a687cc84f300d44508279030e006c320810f1916074c0dc8cbb03be2fbc2cb865d207e3c9a13cc187003600ec320823100c20a4c0878c8b03a606e465d81df17de20bc3de879300ca0f8c1f98ca9019e113461084a9010e116c10f426f966e190427e8035114209e4030828f04de0402147c4fd007608741dd8c212032116c22e90b3196509e627e854f006a09e408082ad043a1fe429d8c2084f313f401a88a10c8209be66384fd200e399c6fe810f09a2322c65481d3037232ec5f78171094509ae1d782d109f909960808251875e08e601984fc84570e3c27e42258eb215dc0fd421f80860914637420b9e4e2fba102c61d0441080e47783f5063a0c8c78c828e83df169c6f64193832600fc11d87b683cf0dfc0ff41df9986061c6598cbb209a0fd42de85970472178c5f7884903721e4c2088c8a833b06b40cf8cbb0c3a2ee20bdc1bf17dd058665d84a3222632a20aec17b17dd056e35586c10ead04e612e83f88247038c1d940bf947a081410140458bca011451e8205027202fc09141398c16183427741238bca01141028a3d0b5a149422484ef0dbe163205fc5891b79011654a860f0b5a0114292844908ae02fc09c838f015902fe6f086e306ca04f46bf839f1211029652a820b1569028616680e90e42083c4d140778c260bd202bce0902323e4a029c5c304de178a006c00d00a601dc07d806102021b1c3658123013a02842aa805702d61a0c323856b0b0604d41d38fd90ef2158c1038b69096e10941e7405780ee03ec36586c7041a048c2aa80a1013a1ad40308053001a057414281ef025e428c02b842f1c5a418c3a58909025e0e340a080bf01be029205fc54b08de0ec202bc00d00a601dc07d81010d6a1b1c36581230aaa083404e806102ba0a140f78565025e40242e0828307a60d3c1d883f51212015c0ad80bf033a236c47a864b0456058447e8b790cda0f0470e419d801a014c03b80fb0d8e1b2c091815d050a018480485c100ae0f4c1a783b107ea04040ad86b5017e16f40c3867906b6067448788e3077e19240f389290dda30920cec15d050a03ec030900900ee1b1c00681010506077c36583d3069e0ec41fa85c100ae1d640a988a110e60cd46a08509125223a415888de82b72484481890d1a82056a0aec07701f61b2c1e986b5017e048c053845d1c7a2492091c07701f61b2c35a8053001a004c0918fdd0d7602fc1e9828510821174490890302a222bc759815b82a6226a091c013005a0b2c16f8eff001a03ec01682df0596009401880770d961b1c02987790ac6056c533812282b7108c1a783d307620fd448940fb80ee014c0068105148a1d443bc80fb024704d404682d506960dfc319813f059503ee082808d001a01dc029877905aa1d44522859f043e13bc165819d02b501de029800d076e048c03b810500a6003407d837f070a1b8c1c4858b163a0afc5ad8011045a004a07dc12300ee04140468751148a003413182650da603ec09a835106963124165802d21d503ee046865b0b3e2c7427782df04a203ec0ae412380ee04140468751148a1a0c323856b024501de03080770d0608941a58b1c844b018403b808d0ad6191c341818300a6003442f8f3309d6048e277834b059501de0068053076e0bd2029c053202e014c03b854f0abe018409183d30ade023426f812a824702ec1c786a500c2366c2a7855f093a19ac142808d0c5a04ac0168a2914620b845154077871e004c082808d044a18b2029c00d006a1d643b78052801b01dc0468123148a1d44006862d0aaa1234135813d06ca0822135c077001a18b409185550ea2291404682cb04d61b8c104858b1a4909ae03b800d056e18b2006c077011a0034112c02d05be05741654123844a01de08283af05ea01dc09186c907a615a4496424983de0a14760866a83df3e1421780c6824707bc082834f075e0bd403b81fb0e36048a03bc38f00ed07be07181ef044b01840b5858b075609da0f7c08d0d9e184c1b28702833b00440068eb7002506162968539026a) (ReplayFast.packedGroup 6 0x1c81e8b65003e1904066829d005601241f1841b1976165c2de83e6809307447c4402b800e2ee43208cb3009a2bfc025809101620124066903d03a202bc14e8b651976413400f85970b7a36c43da88290bc60f8c1f6807f005632a2024c641000e013457f8091016232cc62881050d1a012436888c702f6001c659804d15fe024432080b118a21a3408280490da2231c5dc8cbb004a02240258aa7155608ec0598e9507c6055c8758263091902ce0128bb902320cd45b282d3059e23946628c73045a07dc096404983ae01245f7823b04c622ea058cbb90162314408281a1031232ec0248bee8163061c5dc903d015e32ec0c78bef04a63d2c17f8136815f40f45b28aa7155636b40128403044a331c3638de505a6331204ccc51197621745f74091800e013457f805f99162ee44f882db16ca034c06e404d800e2ee402f804d18a20244057885d01322fbc64580c10692163c2d185a1195233144f882db0dc22d9442a8ce509920ad2057ccb30c8232ec826859718d10266048804d18a2001c5dc885d17de026410e8c2081330634051801b0132041c4b34091809a314404880af1556001c1268aa70c82024c3238507018a3b140588c8b0baa27c2058c1d3052e08e408040af9772001c42e8bef031a006c6108099021e322c0e982648133090479d87bd0f2600fc0314091809a31445dc8cb3000e190465d904d0b2e16f40d383f50bc6211442487fd0f2609440808091184209845f781b91916043c848409184a232ec5538aab012609342d286810556191c2c1858b001a3e1409d82950dfa12e426383931951013602f8cb3000e2ee432082730d1a067c082804d012232ec36888c71222077412f80830c8e3b12048c04d000e09cc082809117de0f6c33e83790b9d0246026800704e602240828bb9033e32cc00d8aa715561b6c1f784171952114c131812a809b09cc0828bb9033e32cc3468091197605740518273009902460cf857a809b0264484400797722cdc0038c51020a08f40268aff0036067c0488cb308ba1a340578a630fa61f3c3d888270af23c22057cc5119661a3459b808d154e2aac057810f191602c45f786db08c20fd41f785ff197632a40ff841708a6111c78740b198a232cc3468b3708ba190405884751cba14a429e85488163248c7b688c2815f32cc22e803b047a19040c9806317de1e343cb80b30286097447086471f55024659b800718a2013457f8bb9033e006c01d8105011a2a9c5558091020e064c0318bef0f1e1ebc03780cf016232a4645826705ba32ec66289f105b617442d38b6503de10a408e4091966e001c628804d15fe2ee40cf801b007604140468aa71556228405780cf1952099c65d810f191602c45f780910db61ee41f187fd016a00b4875813f027a111410340b599522d9406d89291e7a0d1c21d84fd0d8a12ba058c00718a22cdc0268aff020a033c6548267197617445dc819f038202c4463800d0d8a169c05a84fc816319e434585fd01c6331a057cc51033e00ec11e864100de1eb43d78d730fa20244531828717de096c04cc5bf073501be374884b19762204654404d800e314459b8bb9015e19e404c804f17de06242e2806f14c20094082808d21d60e3c02684fc80df2ee40038c510132013c5f78189007202443dc87af016202bc0128105011a2a9c555806f203a32a442580fb21d62b4c22784451e1e02ac3714099816202bc0128007020a023459b8c511772005404c8cbb0b7a05d40b8807c82eb06842cb83e30942103c79681d90bea32a20b8c0251a1a31445dc81a1020a023400a8e0916ca035400f81711b6203ec0c090ea82e32a9c55587ad1ae63ea45f782db01b30a2464540998cf2429436282e3030e075c27e8cc717de322c04c83a31c4d02c60578007020a314459b8bb90c821b4406c8171045a02c20b8cb37000e314465986411772041405786d101b2397422e88e10da619e4027805117de06242e288c314c205d402640d98cf202340ec8e2301b2013c5ac8bee81b332a401280151a1a02c45698e0912522d9406a84bb12c23312058c02500fa17c472d40af804a001c6288b370c8202bc659845d0d1a248c67f84771cba03bc1f08e5500f902be0128007166e314411e8bb90c8202c40c380af0386013c12d80d907760acc654840110950366082808d21d6097407640af8162061c0128007020a02346288b37177219045538aab17de010c04885c50f721ebc06c90eb0aaa11141038f0f015e04f40988eff0bed0366628884b1952220412d8a60816300940038c51166e2ee40588bef0086062404887b90f5e03644258ca9081e407404040d99772001c6288bef03122cdc02180910f721ff4082808d0c822a9c55590eb0bfa033c21d8555088a32a401185a3040e0ee468683e300660f92058c00718a22ee432082e31976096c0d088c6800f2cdc5dc8641154e2aac0038aff004a0334058821d1842373c3e287b10f0a0364659817103aa062c5f782e31f6a0a2465d840f1916165c65481a51bf507560c381bb0415062e793818f02f232ea0b8c6cb054213f42528035010103660588b37043a30846e787c90fde090c302800715fe11744de8cbb02e219e4030865101b217145f74171800e2bfc058821d18422cdc6e787c90fde26f465d81d50f8a1e1432080cd004a2ee45538aab055a)) (q (ReplayFast.packedGroup 6 0x1ac4844005800e000c661800504b231440118029198e3b4c1cb83a30a3e322c1c2833a800b0014014c0070006330c484802300ba030c66340238e9e00260718776800b001c1cb803511420cb40118931000a053445b88a50e0209f2002c003198619cc5fd800712620e5c01a88a1065a153c0028aa7155604bc308866f1ef2172c2e986b31d42002465d8bef19522bfc2ee829b122a237c384827c8047000c661874f12621da46634005800e001405180351142061c19783411915007e3358b36803b24240bb8019806a02ec04a88a0800b061c0038019000a31440358100800b006433c80070006330c13f890900923aa480380050d5e32ea00cc931030e001c1408c5102020ebc73385fb09ba32ea003c4fd01c6000c66184fd0e9e1de2002c1a1035a065457f8bef008e2ee2001c01d0006001c00281b1003d001600e800318a200ac002823d046e09d459b833318410016015801919663144346801d0046001c3208029000900ae00e80030032001c32086910da100a600c8cb30d1a00740118007118e06d40d981b702e62bfc64582031975007600c8cb317de0074628868d0006001c3208931005e1bea00ec003003a007e0268100803b000c003801f15fe006465981c90a360582002c8bb20762392001c0191966008c003822704423144610868d00063c8459b4003800e089c6288221184208dc00c8cb30d1a00bc011864100062bfc00286d1003a06d45f783bd1ac500767f183bb1caa150a002cf31000d000e003822718a208846108237003232cc34680231de20a2c00180050fa61f3c3c883bd00ca2fbc1fa831719750066029802915fe00ac628847b0046001c02f81fb00c600dc45e88c502a2054c45188a11d6626e4781892917de13fc2a28acf032620cc00c801d19d900de011847b005600a4029805f00c62bfc01b8c5080c707ec57f8c8b0736043c48288a1024234f406b8d371251017e0148aff00a6017c645810f006a228202fc02b00a6008c003864100be22f401780351142053445180bb024e096c463405f80522bfc0158c51004600de0038641039a06cc65d825b17de08ec62184a31ae632a43e780370b6e058c14540538056008c07184fd198e0ecc02e819720ce232a024c0e31da613f2014c007005631440118049184208dc0318bef00de073c0e58cbb191600a41de87cf064a13ca014c00700be00a4029830b1d29014e0158641000e01bc0e7825b1976018c5f7805f18a2012461082370c0a008c1f1840f00a501be0318bef00be012c0158c510092308411b8605000e00a4011864105e642941f1840f1976096c029cca90b2a014c215843b02a9018e003805f01ba00a45538aab036a011c684851901e609a485d405f805601246108007005231440118b37010e017c5f781b51a1217641f1840f197632a42ca8f2d1086351c347893e80bf2cdc6288c21046e181401180070c8205942e282711b2622ec31181cb1976322c38f8695198901260038221000e188c65d80490396322c02f871f1989017e075800680931a64003402b84a2001c015824b04363abc155865d045500ae610800700560122026c023075e13f4663812900ba232a015c007003e2bfc01181c5039206c4645863917de043c01f824102da1ef43c988a100c601a469e801d07c6352c654401f800e071c00f40238046061c02480068047061c0038c5100462bfc0d6819d1976088434d4023800e00bc6288023166e061c320802b008e02045f781951976081420d807b19660c44470402b800e061c6b8802b1916047c0c38007005e045c62880230c822a9c5558c21009a32ec0ca8bef009e42ec0a588f8809b00ac645811916ca047c0c38007005e045c7e38cc500462cdc5538aab0b5618742018dcf18ee431c3e28ca907c611aa015c007005e31440c38aa7155606ac0d4819119762bfc5f780471ea6342428c80f908120c3c27d4023800e008c57f818700563144024c265044d00ae0c381ad170a32ea011c007030e007c628802b004632ea015c1ab032a322c7818bee80472e14003401f84d6040411340079772001c015801f00462bfc0258187154e2aac8528cbb031e069406c8bee8047069c0cf818d0131007e00f81050056001c5538aab0046013402f8bef0092027c39b4049810611a41758da7009204fc3ec405f809a008c003806f15fe017c4a2406f803e31440158bb91886370c037405f803e008c026800718a2017c1cd823b0b8a04140158bb9154e2aac02580dd2012116c2348049089e0acc09f8ca90fb2212c1a582fd0f5a3fa476888270bfe1d0432b405f98a208ec05189b0809b007c0828263000d008e003801f020a098c5dc8007005601346548023011204146288aa7155605142b585071b3604ec1bc8c490b9e1aec0ec8bef0212064c57f40498126051c78782fa803f017c00f8aff0056001c5dc8091014601bc10e87ad18420ef45f7805510ba0a0c1758cbb009206e41508c8b0e42331c0578ec91916028c57f84990196043c192894a815f02241f183f31952113401883cb0e9212ba024c2ad1a420122048c2510556197427e838f093a0f5202fc257000d013622680310d75007e003801f00bd012624e84fc803f1904066802b000e2ee481e81d1053a2d9400f80490cf20ab4129824d17de30841de81790f5a36c465d40499772) (ReplayFast.packedGroup 6 0x3bb400f404783f6011c5f8860116e62fd43a0867915b62cfc14887ad0f66209c3c98493118a01a401c8489018a2fac22d86c50c721932023c66304da40242e08b7315b600e4249401b800a00a40088105001e000c87480470036012e7a5838707b5006e33c8bdb16e62b6c2ce801a808f003c874800500520044051810503ca07ec001803f0b3a011c0258c5315ce08cc176833f065218ea025c04b160208ec45d404b8b3a19e400dc01b1142387c024c1531189011e01480238cc6008c304403f8e8219e45df8b8f159a00fc003874f1775001e3008006805300ac002800f00521cd40518389070a2d6c36a82e8808718042e2862519c6193a015c665070a0184082802903e2028c046800f000a158c1dd809f00561b44023838916b63edc02489a709de010c00a8ec320c22dec21b4043870a2d6c7db813101aa258402140498cca02e409880df028214a413189a8808f12d47c882e8805700a4030809f020a02343328231000a1d0433c8003005612dc3788a7d155a0054362860104c6097401c8a590842164c52e402b871200a403083bb070a0414051800f000a158c5ad8fb70df200ac24d89a709de010e19c82de80570e1400280290146003c5ad8061013e0eec08281f1011a129c01e810304c6097401580571b9a2e72015c02b01e100f65bd82e880570f84157402980c20414046800f000a00341b9837f071207fc5ad85830b1600a406782548053161c03086650da23dc413d80aa801f003c030810504c6003c03081050cca08c40c3800503f61d0433c800304ba00640148c5316722fc4108802b1dc232f2015c1870be217b43628cb5088210ec21e8ea1195500a60c386790c0200a45928b131632084c2e282ef0003193c000872310b500a630081870cf2004c5ed8b73042600a45f586c50c72193c4138d6280531174203828a8033332c59e8bf50027010c2c9400f800a003c00981050022006430483bb134e1ce40fd85630e9e0d2c37884ef1695008e1c080c68033003c0098105004600f43688019000a004404681870e8219e4001809f0776129c1f180290056103c01b8047176e2c4c4c6828c808f011c59a844b15f9011e2ce86010b7a0a344218845104e1ebc3278f090b8d00de5c78c4f00422b9a015c3e3000627b40158b8f1896313c42583d7051900ae3008741006e08f40158bb70b7a35d4146403da0120a9a01bce89166900ae11e844310964164656402987c6061c65e8c53177600a48048071081e2ce400a8cab058a212c0df87ad17e235cc85640299776061c0ee8b010ec62cfc00d8b390f661e4c8504023803200140098011020a003c0c38563000617c460280230776269c7b78029155a32d45dd8cc9195613bc21e83f113d500a62f8801300220eec7b7800f020a269c602808d030e158c33c8003005200ac6258a9b194a13bc47082cb02be031c7fb83871a2d00ae2f883bb1ede00ac21e8cb7153e13bc1738b6280572ed421e8bb2805318040148bbd148e2ed45d9859909de408c5a383ff10a100a62ce862510a21ec468e884b16c22a6c277402383f60c6444084a700162efc6658caf087600f200fc381040100660078013020a00441dd89a7011a158c6ef82010e7204d41144011820a02342b1800d0c8e00440fe40138542003400f82a1001a0a940078187000a07ec2b187410cf2000c17a820d0d6a3b2436382bb07a60d3c30085910b7a004c21d801907620fd432a828d1086209c326845d050a031c141812f0aaa05bc1308c1b0e9619b200cc0030c02061c0dd9009050a11840b740138b7a000c300818707aa0a1422e84610c9a216c423828d07c60fd41f68ea7076206ec5f4400f800a07ec331801919063a6400782a5054200340098ea7003e0bd476486c7108200940868912803f158c046816b0c8e00462b5818501f9003e0028019001e041474c8c830cc6004427a870f0e161d347fc858d0bda3bba008c08d00220da41bd86630702158c7be801f08ee11cc36285290a6a07740f1802300b213ec5af811080472d6c7048110803f198c04680111efa0d2c1bd83810ac6138c27b84e907be0f8402d81dd0bda1b1437f84750dae14a470d80730df1004633182011b52185c7fc847509ea0f843ab86c503ba078c18080c8801f04140468e991906198c2b1802503b2028c00882011b52185c7fc84e309d20f84277807d001e415a008c0a3020a007c09a837b19060d2c008801500da0cea008c01100fa382406a401f83ea0dec3318c8309c213141a58b9d01521bdc2c48fe50d8a11dc42083e101be01f200cc08900320a84082801f00460e0431a402380520a8401181dc80530e041ed402383ea022433185630bce17b480a8e2f0b1a1b141c084b51b363e141a5846707c214a470d84fb074a044200fc0190542041405180890cc643846d4801f128a0bac7c281dd0d8a0e2a00fc019054204147f48da921c20e1c2c58563013e04bc5958b69096e02ac27782b905950066044866308b6061c00281fb0e8219e40018019028a0aec08282f50c021b2c36383d3069e16f4326885b108e0a341f183f507620094025807d045a43aa00cc0890cc61ce41c08fa321d604d40de400784760bba002c05d1212044c05d90d48007000c6618007000a02ec00c872f0cca031c00f4019800a001c0118177072e0062011c005000e))) (q (q (ReplayFast.packedGroup 6 0x4e04e8555003e028c1b480270b0e00a4152836503b607f400981ae8053161c05186a7047e0bd4014829903f9009e00f855506d2027409a80a30042009c11f8029053205ac17a8449001d00a605181db00222a2409c8838804f0a9409140218aaa007c09a80a3004208fc15283650c5603b408240218862162c2c1800f0c1e2b0414f84d6801f00640078540803b1244071801d0042007c1b383b3004b0cdc24140218042007601980a3003a00942ae82f6804b007c1b3848301c607240e382a5038a007c1b380a31aa6008c11f8025087606c408389ad045a444c01c8ef3084d009600f80a3022a00944d685231eee12bc0778c2c804b053c074401d81c6028c00f8d53026a005c0e281c9005e05042aa81150c5a0072011c05d06d2007a010d0670245000e1098002803f038c0b3401d814203a41e68ca0803708542064019814a019a009c4510209003e2998a7906d9001e2ab8b6d1072368c2248a8908ae001c317862b08a2003a003c55710722a241c78011000e0b64172400f8cc2003a008c6670de1003e09a8d7e800f17cc58e80451695001603580050039000600287410006003c00d8001000e1dc400c8023000a000c3a0800f003600040038771003200a40088679003e004c59c8b25158a067c6994013800a003c014801b0002001c3b880030e82006400f801100422c04629803b033e004a010c003000a003c014801b0002001c3b887410032007c2ce80110cf2180401086d103da009478482910f5a1ebc21d88270fa2298c01b8c4f07c616f430384a6804b105457340218ee21d0400c801f0d8a00845738afb047a238445d847700820f8479f40218076004c0cf81a30b92010200fcb8f16262eec11e88e6803319e454b86b51d92040401f8101007a00645808ac515f6034402f40198202069c37487b51052006459c8b3307ea0a3200cc03b0202069c009c493009222f2003c005002d0006014800f0032001c000801b0052003c00281fb0e822fd45b98b190ee2004c5ed81a117da1ab4362802117e223845f5401383f62fd433c86b51d92040400f40078002006c014800f000a07ec3a08679000e004c35a87711d92012c00c8b19003f2fc45f580d1043a2f5a00cc5631e8237a438885810b12175c027830d06020c240548b9d1e862f1c37a401383f6158c3788bf51e82013c6f487110bae0c34180830909f602a408d8026800f00a4000801b001e008c0038b1917b622ec11e8bf1000f3d046f5837b0981000600d8029001e1d0433c8003003e00640088023004a00040098ff318a5000659c8b250c021714003823b0001008e0028029003607ec33c860907020c1c1e3401982ca006c014800503f61d0433c80030046010c59e8019198201dc2e1818305f21442021c023003600a4007800503f61d0433c80030d6a1dc4764804b007a170c0218b39043a0be461140438026087458f82411175009658980131775007e00281fb003e008c01286b5000a07ec0118025003600a400787410cf2012c0518ec9007a063c01fc32716262eec0688062807b2cd465e8cb101a2087460f4025a1fe2efa011c01b0052003c00281fb0e8219e436386c90d62332c59e8cb90096034402b401f800a007c01186ad003e001401186c5005200440b2801b0e8219e40018021004a2e3c5398c53189a1674021843b087a388c625402583122c4c5dd88e11769008e0fd90550015008600280290022028c082808d004a006c00781fb0ac60c4471f808100fe03dc0288ff908f2080429a837b0d8a2b546d6870d0079007e7678c4f03122eda00dc029001e006c011816500420414044801f0081008600280290036008c00781fb0096028c01f802102ca2efc825818f207a33045b582e7199a357c5a5403f82ca052436383dd177d008e00d8029001e008c0828089003e010481481ec8047006c014800f000a07ec02580530146008669086c7008e01340a4401b8052003c00281fb0006006c011804b014600fc0298d210d8e011c0268b7317e22fac5f68adb07ea0082029cbf5009b3d2c02a838707f5012e080877105ea0da4341403f8046006c00281fb0e8219e4001803f009a11ec36586c9064e332c58283d10c022cfc14887ad0f6a10ec4138829009610b40cd404d807e008c00d800503f61d0433c800300b21b1c02680530c0200e4177824100b6018e10e8b7e80b71804177824100b6017e10e8ae280b718041778241167e0a443d688270096016c10e8c1c80b711f4236405999962c1481a8057843a309a029c03f0046006c01487410cf2000c2e0821d08b60134025885b10b21e143e18901183a2dfc60f84bd15c501365dd8cb5197a12f4580404b8c02012a01fc029001e05a4011801b0052003c002803f0d8e011e2b19009128a3e24874851910ae0f6420f80f50a6a1d3418f403f8de21b3480489451f1243a428c8eed0bd603d47178e568047006c014800f000a07ec00186630d6a1ac435b826d177e01dc1e88cb917ea12f48048b04803700a40118029020a011c00d810701120014008800f03f61d0433c8003003e00fc02680c71b36116c01c805309262c02029c6010b8a001c3268ae717f2216a026c381011204140148201070e003c00880a30445012e2e2864c808f006c0838089000a00a40088105001e000c00f804b008d007e80486351f12) (ReplayFast.packedGroup 5 0x22841c383810712007449487690a1a007e47d88e7056223c200ec1eb0a9e157c259850f1bfa1d2c3a68ce901cd006e00188768033054c4504003800600d200ac0030265003600190ae8017000c48440018776115400180012226041400a808b089a00c429f853d0a7214b41c781f3001a04c409a813d00161c0c2c38b5b0da20fac81283c91ee100060308001002a000c29f853d0a7214b40f981350721000600c80150a7e00042d7862b1c5e056a000c01b003a198c00180150032018429f853d0a7214b40f980c7026a444c00082850eaa22a200ec01b002a022c22680310032018429f853d0a7214b40f98d0d2226092200dc01900c2005429981848033005429f853d0a6614e429680190c56196430d801b0bd2444c001853f0eb600aa00dc1350029006600a801908aa444c08240198a7e14cc29c852d0d26025c0f34015a22611540068453002a13240a0401588aa003400a85b30dbe1bf200ac00308aa111c226803108a63f6400c84e9096e12cc00d8751041a02340068101002a3ae40388952803712cc1fb8d4a803311542238453071e38b42a08003222629140308565018e00641af88a91466085c51640198006444c522800d00c215945248a75011a07f40fc817f0155005e00181988027000c044812f0776114410486a906410046759849f03d202dc704400f80061df400b400b8dc60412003c3390007038c00380030066007c1b4823e800f00cc00f8007003a028c1b28a95001a023439480a280070074051800f0066000c1d5800a801f3934003c00f010a003c08a85550146001c34f801f026a04448028739047e003c08a85550146007c09a80070d3e04440089004800f003c08a838f003e002c1b380250016003c08a838f003e155408880a3003a0eac05f834d000e04d422889c90ad20d8c01183650c5e344c0d7823502521362007c01d0025002e005801d001e004e019801f0146078417a400f803a00cc00f834b001e04fc054400f803a002c019801f0246092c0b5858b0b0e160c0468351004604d405185490dee003c010800d09b5002e042801f022a00747268451026a002c1ab85370a621c9c373400b822a115c00f81110246028c822834d0b121a7c00782a51bad000e005801300062efa009c01b2015002e005801b18c9004600f873d003a028c1a8834d087220e431e83ab058d003e00f8555026a007405180e306d2004c1b183650022044400c80270a5e00a41ab800f02fa28e441a4029803a028c72682f71bbe003200cc01d014612cc25a801905ee02ac13b40199c160062013c555026a18cc6df835706c20032008c23f0552004454486331071)) (q (ReplayFast.packedGroup 4 0x4947348079000d003e0028009000224d40058003125a003448e81351c1a24a427f8545032e244c5328489082610fc7d0400d800a00241be88e7000224d4384800b032e15541dd801113e6249418a835f07510016004837d11ce000449a8709032e002c4508017063600142a781eb001a24c4503802d08f621e4322827d1106221c683881510c61a8400783bb013a083c07f80a7048d003e0f580d7005a0014498854f0012000449a891d0c3e026c07f80a708c624947bc80bd12261d2486d400980122284001892d00163e0c4dc892909fe23ec00083c5126900260058153001e0024478400f8016041c00b80051262000449a80e111f50006000800a801324b42af80050a9e000c450814d003a00240ac800d1262399c7248dfd08f6244c26f84e7125224d445a870110420de41c18d1b0026042c4db4001803a008c00e8021004e07ec496800f003200542a980e5099a00047db4015802a142400f892880470e1c7c1400f803a0084013800e804300844508153003a24b2010c00307023e0a00ac0230ed6159c0a98151004a0054450832507061bac01040158ace008c056876b02a622840128027002a3834779880a804f0d6447d40258ace0df47c1402387122022010c8a7116222dc2848c7a803b000c450800b011e0014498800b0006) (q (ReplayFast.packedGroup 1 0xc1bc800111e1000e00588b500363e0a000c2ed0012000449a800b06fa239c00280031d6603d4496800d123a117c492849f016e3824007851900ea) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29706 : (runProg 6 (evenMask 217) (s29706,get4 s29706 0) p29706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u60 := (R (R (R (R (R Z4901 u8 8) u62 62) u72 72) u124 124) u126 126)
  have good : Claims4 f s29706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1094 u81 81),(R (R Z5788 u62 62) u126 126),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1866,Z7572,Z1866,Z1866⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1214,Z6478,Z1214,Z1214⟩,⟨Z2052,Z7728,Z2052,Z2052⟩,Z2844⟩,⟨⟨(R u107 Z557 107),(R (R Z4860 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u95 Z1391 95),(R Z6853 u94 94),(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u43 Z2244 43),(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R Z985 u81 81),(R (R Z5380 u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u95 Z1614 95),Z7417,(R u95 Z1614 95),(R u95 Z1614 95)⟩,(R u113 Z2506 113),Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1127 70),Z5978,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1885,(R Z7601 u94 94),Z1885,Z1885⟩,(R Z2755 u62 62)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1240,(R Z6582 u94 94),Z1240,Z1240⟩,⟨Z2087,Z7765,Z2087,Z2087⟩,Z2864⟩,⟨⟨(R Z612 u80 80),(R (R Z4884 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),Z7103,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2309 45),(R u60 Z3070 60)⟩,⟨⟨Z1002,(R (R Z5452 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u16 Z1642 16),Z7441,(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u49 Z2531 49),Z3403⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1161,Z6304,Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R Z7643 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2787⟩,⟨⟨(R Z347 u72 72),(R (R Z4791 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1308 26),Z6700,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2178,(R Z7790 u94 94),Z2178,Z2178⟩,Z2881⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4950 u62 62) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1465 u90 90) u124 124),Z7168,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u109 Z2328 109),Z3211⟩,⟨⟨Z1024,(R (R Z5586 u62 62) u126 126),Z1024,Z1024⟩,⟨Z1769,Z7475,Z1769,Z1769⟩,(R u49 Z2578 49),Z3517⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,⟨Z1187,Z6384,Z1187,Z1187⟩,⟨Z2018,Z7682,Z2018,Z2018⟩,Z2820⟩,⟨⟨(R u78 Z492 78),(R (R Z4819 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1324 26),Z6808,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2227 107),Z7851,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5204,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z7258 u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u109 (R u107 Z2419 107) 109),Z3272⟩,⟨⟨Z1040,(R (R Z5707 u62 62) u126 126),Z1040,Z1040⟩,⟨(R u107 Z1828 107),Z7511,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u60 Z2648 60),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,(R (R Z5812 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1873,Z7576,Z1873,Z1873⟩,(R u113 Z2708 113)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3885,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1223,Z6492,Z1223,Z1223⟩,⟨Z2060,(R Z7736 u94 94),Z2060,Z2060⟩,Z2848⟩,⟨⟨(R u16 Z576 16),(R (R (R (R Z4866 u8 8) u62 62) u72 72) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u95 Z1397 95),Z6876,(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u60 (R u43 Z2248 43) 60),(R u43 Z3018 43)⟩,⟨⟨Z990,Z5393,Z990,Z990⟩,⟨(R u95 Z1618 95),Z7421,(R u95 Z1618 95),(R u95 Z1618 95)⟩,(R u113 Z2512 113),Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,Z6102,Z1134,Z1134⟩,⟨Z1889,Z7614,Z1889,Z1889⟩,(R Z2760 u62 62)⟩,⟨⟨Z314,(R (R Z4774 u8 8) u72 72),Z314,Z314⟩,⟨(R Z1250 u72 72),(R Z6587 u94 94),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2098 u72 72),(R Z7778 u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2869⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z7119 u94 94),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,(R u109 Z2315 109),(R u60 Z3076 60)⟩,⟨⟨Z1006,(R (R Z5497 u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1647 u31 31),Z7448,(R Z1647 u31 31),(R Z1647 u31 31)⟩,(R u113 Z2551 113),Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1175,(R Z6316 u94 94),Z1175,Z1175⟩,⟨(R u70 Z1979 70),Z7651,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2803⟩,⟨⟨(R Z351 u72 72),(R (R (R (R Z4797 u8 8) u62 62) u72 72) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1312 26),Z6780,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2201,(R Z7794 u94 94),Z2201,Z2201⟩,Z2885⟩,⟨⟨(R u95 Z767 95),(R (R Z5010 u62 62) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1492 u31 31),Z7200,(R Z1492 u31 31),(R Z1492 u31 31)⟩,(R u45 Z2334 45),(R Z3237 u31 31)⟩,⟨⟨Z1028,Z5662,Z1028,Z1028⟩,⟨Z1775,Z7481,Z1775,Z1775⟩,(R u49 Z2591 49),Z3525⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3854,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u95 Z1191 95),Z6410,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2026,(R Z7688 u94 94),Z2026,Z2026⟩,Z2830⟩,⟨⟨(R Z509 u90 90),(R (R Z4840 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1330 26),Z6824,(R u26 Z1330 26),(R u26 Z1330 26)⟩,(R u107 Z2232 107),Z2942⟩,⟨⟨(R Z957 u17 17),(R (R Z5283 u62 62) u126 126),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u95 Z1602 95),(R Z7263 u94 94),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u16 Z2455 16),(R u60 Z3282 60)⟩,⟨⟨(R Z1063 u17 17),(R (R Z5745 u62 62) u126 126),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1843,(R Z7532 u94 94),Z1843,Z1843⟩,Z2664,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R (R Z5841 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1877,(R Z7588 u94 94),Z1877,Z1877⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4737 u8 8) u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1227 u8 8),(R Z6534 u94 94),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2072 u8 8),(R Z7740 u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2852⟩,⟨⟨Z589,(R (R Z4872 u8 8) u72 72),Z589,Z589⟩,⟨Z1410,Z7069,Z1410,Z1410⟩,(R u107 Z2270 107),(R u107 Z3044 107)⟩,⟨⟨Z994,(R (R Z5410 u62 62) u126 126),Z994,Z994⟩,⟨(R u95 Z1622 95),Z7428,(R u95 Z1622 95),(R u95 Z1622 95)⟩,(R u49 Z2523 49),Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1148,(R Z6134 u94 94),Z1148,Z1148⟩,⟨(R u109 Z1924 109),Z7625,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2773⟩,⟨⟨(R Z323 u8 8),(R (R Z4779 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1255 26),(R Z6596 u94 94),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7782 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2873⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,(R Z7138 u94 94),Z1444,Z1444⟩,(R u109 Z2320 109),(R u45 Z3117 45)⟩,⟨⟨Z1016,(R (R Z5549 u62 62) u126 126),Z1016,Z1016⟩,⟨Z1669,Z7452,Z1669,Z1669⟩,(R u113 Z2555 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u95 Z1179 95),Z6342,(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u70 Z1985 70),(R Z7656 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2810⟩,⟨⟨(R u65 Z434 65),(R (R Z4804 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1316 26),Z6789,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2206,Z7839,Z2206,Z2206⟩,Z2889⟩,⟨⟨(R u16 Z787 16),(R (R Z5034 u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1507 95),(R Z7229 u94 94),(R u95 Z1507 95),(R u95 Z1507 95)⟩,(R u109 Z2360 109),(R u95 Z3250 95)⟩,⟨⟨Z1032,Z5682,Z1032,Z1032⟩,⟨(R Z1782 u97 97),Z7485,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2605 113),Z3546⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1197,Z6430,Z1197,Z1197⟩,⟨Z2043,Z7696,Z2043,Z2043⟩,Z2836⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1368,(R Z6839 u94 94),Z1368,Z1368⟩,(R u107 Z2236 107),(R u60 Z2960 60)⟩,⟨⟨(R Z962 u17 17),(R (R Z5308 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u95 Z1606 95),Z7399,(R u95 Z1606 95),(R u95 Z1606 95)⟩,(R Z2483 u80 80),Z3299⟩,⟨⟨Z1070,(R (R Z5766 u62 62) u126 126),Z1070,Z1070⟩,⟨Z1851,(R Z7536 u94 94),Z1851,Z1851⟩,Z2673,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u6 6),(R (R Z5864 u62 62) u126 126),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1881,Z7596,Z1881,Z1881⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4743 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1232,Z6562,Z1232,Z1232⟩,⟨Z2080,Z7761,Z2080,Z2080⟩,Z2856⟩,⟨⟨Z605,(R (R Z4878 u8 8) u72 72),Z605,Z605⟩,⟨(R u60 (R u26 Z1417 26) 60),(R Z7086 u94 94),(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,(R u107 Z2277 107),(R u60 Z3061 60)⟩,⟨⟨Z998,(R (R Z5417 u62 62) u126 126),Z998,Z998⟩,⟨Z1636,Z7432,Z1636,Z1636⟩,(R u49 Z2527 49),Z3384⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1154,Z6296,Z1154,Z1154⟩,⟨(R Z1939 u97 97),Z7629,(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2783⟩,⟨⟨Z342,(R (R Z4784 u8 8) u72 72),Z342,Z342⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z6600 u94 94),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2155,(R Z7786 u94 94),Z2155,Z2155⟩,Z2877⟩,⟨⟨(R u109 Z659 109),Z4936,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7142 u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u109 Z2324 109),(R u109 Z3147 109)⟩,⟨⟨Z1020,(R (R Z5575 u62 62) u126 126),Z1020,Z1020⟩,⟨(R Z1754 u33 33),(R Z7457 u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2574,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u95 Z1183 95),Z6350,(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1990,Z7671,Z1990,Z1990⟩,Z2815⟩,⟨⟨(R u26 Z469 26),(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1320 26),Z6796,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2222 43),Z7846,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2893⟩,⟨⟨Z922,(R (R Z5049 u62 62) u126 126),Z922,Z922⟩,⟨(R u26 Z1520 26),Z7246,(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3264⟩,⟨⟨Z1036,(R (R Z5700 u62 62) u126 126),Z1036,Z1036⟩,⟨(R u107 Z1815 107),Z7499,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2626,Z3564⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,⟨Z1206,Z6448,Z1206,Z1206⟩,⟨Z2048,(R Z7704 u94 94),Z2048,Z2048⟩,Z2840⟩,⟨⟨(R u107 Z548 107),(R (R Z4855 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1383 u31 31),(R Z6849 u94 94),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u107 Z2240 107),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z972,(R (R Z5338 u62 62) u126 126),Z972,Z972⟩,⟨(R u95 Z1610 95),Z7410,(R u95 Z1610 95),(R u95 Z1610 95)⟩,(R u49 Z2490 49),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z1089 u81 81),(R (R Z5781 u62 62) u126 126),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1859,Z7561,Z1859,Z1859⟩,(R Z2678 u124 124),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z5792,Z1095,Z1095⟩,⟨Z1867,Z7573,Z1867,Z1867⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1216,Z6480,Z1216,Z1216⟩,⟨Z2054,Z7732,Z2054,Z2054⟩,Z2845⟩,⟨⟨(R u107 Z558 107),(R (R Z4861 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u95 Z1393 95),(R Z6854 u94 94),(R u95 Z1393 95),(R u95 Z1393 95)⟩,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R Z986 u81 81),Z5382,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u95 Z1615 95),Z7418,(R u95 Z1615 95),(R u95 Z1615 95)⟩,(R u113 Z2507 113),Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R Z5994 u94 94),Z1128,Z1128⟩,⟨Z1886,(R Z7602 u94 94),Z1886,Z1886⟩,(R Z2756 u62 62)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4768 u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1242,(R Z6584 u94 94),Z1242,Z1242⟩,⟨Z2089,Z7768,Z2089,Z2089⟩,Z2865⟩,⟨⟨(R Z613 u80 80),(R (R Z4885 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),Z7105,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2311 45),(R u60 Z3073 60)⟩,⟨⟨Z1003,(R (R Z5462 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1643,Z7442,Z1643,Z1643⟩,(R u49 Z2532 49),Z3432⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,Z6308,Z1164,Z1164⟩,⟨Z1970,Z7647,Z1970,Z1970⟩,Z2795⟩,⟨⟨(R Z348 u72 72),(R (R Z4792 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1309 26),Z6738,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2179,(R Z7791 u94 94),Z2179,Z2179⟩,Z2882⟩,⟨⟨Z724,(R (R Z4977 u62 62) u126 126),Z724,Z724⟩,⟨Z1466,Z7191,Z1466,Z1466⟩,Z2329,(R Z3234 u31 31)⟩,⟨⟨Z1025,Z5657,Z1025,Z1025⟩,⟨Z1771,Z7478,Z1771,Z1771⟩,(R u49 Z2579 49),Z3519⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3829,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u95 Z1188 95),Z6402,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2020,Z7683,Z2020,Z2020⟩,Z2821⟩,⟨⟨(R u78 Z496 78),(R (R Z4821 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1325 26),(R Z6809 u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2228 107),Z7852,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5256 u62 62) u126 126),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u95 Z1599 95),(R Z7259 u94 94),(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u109 (R u107 Z2420 107) 109),Z3273⟩,⟨⟨Z1041,(R (R Z5723 u62 62) u126 126),Z1041,Z1041⟩,⟨Z1837,(R Z7522 u94 94),Z1837,Z1837⟩,Z2651,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R (R Z5816 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1874,Z7577,Z1874,Z1874⟩,(R u113 Z2712 113)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3886,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1224 u8 8),(R Z6500 u94 94),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2061,(R Z7737 u94 94),Z2061,Z2061⟩,Z2849⟩,⟨⟨(R u16 Z577 16),(R (R Z4868 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1399 95),Z6877,(R u95 Z1399 95),(R u95 Z1399 95)⟩,(R u60 (R u43 Z2250 43) 60),(R u107 Z3037 107)⟩,⟨⟨Z991,(R (R Z5395 u62 62) u126 126),Z991,Z991⟩,⟨(R u95 Z1619 95),Z7422,(R u95 Z1619 95),(R u95 Z1619 95)⟩,(R u113 Z2515 113),Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1137 70),Z6110,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 Z1892 45),Z7619,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2763⟩,⟨⟨Z315,(R (R Z4775 u8 8) u72 72),Z315,Z315⟩,⟨(R Z1251 u72 72),(R Z6588 u94 94),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2099 u72 72),(R Z7779 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2870⟩,⟨⟨(R Z617 u80 80),(R (R Z4894 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1431 60),Z7126,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2316 109),(R u60 Z3077 60)⟩,⟨⟨Z1007,(R (R Z5504 u62 62) u126 126),Z1007,Z1007⟩,⟨(R u95 Z1656 95),Z7449,(R u95 Z1656 95),(R u95 Z1656 95)⟩,(R u113 Z2552 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u95 Z1176 95),Z6332,(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1980,(R Z7653 u94 94),Z1980,Z1980⟩,Z2807⟩,⟨⟨Z352,(R (R Z4798 u8 8) u72 72),Z352,Z352⟩,⟨(R u26 Z1313 26),Z6781,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2202,(R Z7795 u94 94),Z2202,Z2202⟩,Z2886⟩,⟨⟨(R Z772 u80 80),Z5012,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1503 95),Z7201,(R u95 Z1503 95),(R u95 Z1503 95)⟩,(R u109 Z2356 109),(R u95 Z3241 95)⟩,⟨⟨Z1029,(R (R Z5670 u62 62) u126 126),Z1029,Z1029⟩,⟨(R Z1779 u97 97),Z7482,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2602 113),Z3528⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3858,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u95 Z1192 95),(R Z6414 u94 94),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2032,Z7692,Z2032,Z2032⟩,Z2833⟩,⟨⟨Z512,(R (R Z4843 u8 8) u72 72),Z512,Z512⟩,⟨(R u26 Z1331 26),Z6825,(R u26 Z1331 26),(R u26 Z1331 26)⟩,(R u107 Z2233 107),Z2946⟩,⟨⟨(R Z958 u17 17),(R (R Z5290 u62 62) u126 126),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u95 Z1603 95),(R Z7264 u94 94),(R u95 Z1603 95),(R u95 Z1603 95)⟩,Z2456,(R u60 Z3283 60)⟩,⟨⟨(R Z1064 u17 17),(R (R Z5748 u62 62) u126 126),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1847,(R Z7533 u94 94),Z1847,Z1847⟩,Z2666,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5855 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1878,Z7592,Z1878,Z1878⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4740 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1228,Z6550,Z1228,Z1228⟩,⟨Z2076,Z7753,Z2076,Z2076⟩,Z2853⟩,⟨⟨Z593,(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),Z593,Z593⟩,⟨Z1413,(R Z7073 u94 94),Z1413,Z1413⟩,(R u107 Z2272 107),(R u107 Z3045 107)⟩,⟨⟨Z995,Z5411,Z995,Z995⟩,⟨(R u95 Z1623 95),Z7429,(R u95 Z1623 95),(R u95 Z1623 95)⟩,(R u49 Z2524 49),Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,Z6156,Z1149,Z1149⟩,⟨(R u109 Z1925 109),Z7626,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2776⟩,⟨⟨(R Z324 u8 8),(R (R Z4780 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1267,(R Z6597 u94 94),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7783 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2874⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4900 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1445,(R Z7139 u94 94),Z1445,Z1445⟩,(R u109 Z2321 109),(R u45 Z3121 45)⟩,⟨⟨Z1017,(R (R Z5557 u62 62) u126 126),Z1017,Z1017⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7454 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u113 Z2556 113),Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,Z6344,Z1180,Z1180⟩,⟨(R u70 Z1987 70),(R Z7657 u94 94),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2811⟩,⟨⟨(R u65 Z440 65),(R (R Z4805 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1317 26),Z6790,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2211 43),Z7842,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2890⟩,⟨⟨(R u16 Z796 16),(R (R Z5040 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1509,Z7236,Z1509,Z1509⟩,(R u109 (R u78 Z2362 78) 109),(R u95 Z3252 95)⟩,⟨⟨Z1033,(R (R Z5685 u62 62) u126 126),Z1033,Z1033⟩,⟨Z1784,Z7488,Z1784,Z1784⟩,(R u113 Z2614 113),Z3547⟩⟩,⟨⟨⟨Z181,Z3862,Z181,Z181⟩,⟨Z1201,Z6434,Z1201,Z1201⟩,⟨Z2044,(R Z7701 u94 94),Z2044,Z2044⟩,Z2837⟩,⟨⟨(R u107 Z542 107),(R (R Z4848 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1374,Z6843,Z1374,Z1374⟩,(R u107 Z2237 107),(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨Z967,(R (R Z5312 u62 62) u126 126),Z967,Z967⟩,⟨(R u95 Z1607 95),(R Z7402 u94 94),(R u95 Z1607 95),(R u95 Z1607 95)⟩,(R Z2484 u80 80),Z3300⟩,⟨⟨Z1076,(R (R Z5772 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1853,(R Z7537 u94 94),Z1853,Z1853⟩,(R Z2675 u124 124),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,Z5865,Z1122,Z1122⟩,⟨Z1882,(R Z7598 u94 94),Z1882,Z1882⟩,Z2731⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4744 u8 8) u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1234,(R Z6574 u94 94),Z1234,Z1234⟩,⟨Z2081,Z7762,Z2081,Z2081⟩,Z2858⟩,⟨⟨Z606,(R (R Z4879 u8 8) u72 72),Z606,Z606⟩,⟨Z1419,Z7091,Z1419,Z1419⟩,(R u45 Z2297 45),(R u60 Z3063 60)⟩,⟨⟨Z999,Z5422,Z999,Z999⟩,⟨(R u16 Z1637 16),Z7433,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u49 Z2528 49),Z3385⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z6298,Z1155,Z1155⟩,⟨Z1943,Z7632,Z1943,Z1943⟩,(R Z2784 u126 126)⟩,⟨⟨Z343,(R (R Z4785 u8 8) u72 72),Z343,Z343⟩,⟨(R (R Z1304 u81 81) u90 90),Z6682,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2175,(R Z7787 u94 94),Z2175,Z2175⟩,Z2878⟩,⟨⟨(R u109 Z660 109),Z4940,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7143 u94 94),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u109 Z2325 109),(R u109 Z3150 109)⟩,⟨⟨Z1021,(R (R Z5579 u62 62) u126 126),Z1021,Z1021⟩,⟨(R Z1755 u33 33),(R Z7458 u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2575,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,Z6364,Z1184,Z1184⟩,⟨Z1996,Z7678,Z1996,Z1996⟩,Z2816⟩,⟨⟨(R u26 Z475 26),(R (R Z4815 u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1321 26),(R Z6797 u94 94),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2224 43),Z7848,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2916⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5052 u62 62) u126 126),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1521,Z7247,Z1521,Z1521⟩,(R u45 (R u43 Z2394 43) 45),(R u60 Z3269 60)⟩,⟨⟨Z1037,Z5701,Z1037,Z1037⟩,⟨(R u107 Z1818 107),(R Z7503 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3572⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3868,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1208,Z6454,Z1208,Z1208⟩,⟨Z2049,Z7716,Z2049,Z2049⟩,Z2841⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1385 u31 31),(R Z6850 u94 94),(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u107 Z2241 107),(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z979,Z5353,Z979,Z979⟩,⟨(R u95 Z1611 95),Z7411,(R u95 Z1611 95),(R u95 Z1611 95)⟩,(R u49 Z2491 49),(R Z3314 u126 126)⟩,⟨⟨(R Z1090 u81 81),Z5782,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1862,Z7566,Z1862,Z1862⟩,(R Z2679 u124 124),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R (R Z5794 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1869,Z7574,Z1869,Z1869⟩,(R u49 Z2694 49)⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨Z1219,Z6486,Z1219,Z1219⟩,⟨Z2055,(R Z7734 u94 94),Z2055,Z2055⟩,Z2846⟩,⟨⟨Z559,(R (R Z4863 u8 8) u72 72),Z559,Z559⟩,⟨Z1394,(R Z6855 u94 94),Z1394,Z1394⟩,(R u43 Z2246 43),(R u43 Z3011 43)⟩,⟨⟨(R Z988 u81 81),(R (R Z5388 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u95 Z1616 95),Z7419,(R u95 Z1616 95),(R u95 Z1616 95)⟩,(R u113 Z2508 113),Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1131 70),(R Z5996 u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(R Z7603 u94 94),Z1887,Z1887⟩,Z2757⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4770 u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1245,(R Z6585 u94 94),Z1245,Z1245⟩,⟨Z2092,(R Z7776 u94 94),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z7109 u94 94),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,(R u45 Z2312 45),(R u60 Z3074 60)⟩,⟨⟨Z1004,(R (R Z5479 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u16 Z1644 16),Z7443,(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u113 Z2549 113),Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,Z6312,Z1167,Z1167⟩,⟨(R u70 Z1973 70),Z7648,(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2796⟩,⟨⟨(R Z349 u72 72),(R (R Z4794 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1310 26),(R Z6739 u94 94),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2197,(R Z7792 u94 94),Z2197,Z2197⟩,Z2883⟩,⟨⟨(R Z750 u31 31),(R (R Z5000 u62 62) u126 126),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R Z1487 u31 31),Z7192,(R Z1487 u31 31),(R Z1487 u31 31)⟩,(R u45 Z2330 45),(R Z3235 u31 31)⟩,⟨⟨Z1026,Z5658,Z1026,Z1026⟩,⟨Z1772,Z7479,Z1772,Z1772⟩,(R u49 Z2588 49),Z3521⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3830,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u95 Z1189 95),Z6404,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2023,Z7684,Z2023,Z2023⟩,Z2822⟩,⟨⟨(R u78 Z498 78),(R (R Z4822 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1326 26),Z6814,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u107 Z2229 107),(R u113 Z2934 113)⟩,⟨⟨Z936,(R (R Z5266 u62 62) u126 126),Z936,Z936⟩,⟨(R u95 Z1600 95),(R Z7261 u94 94),(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3274⟩,⟨⟨Z1042,(R (R Z5730 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1840,Z7526,Z1840,Z1840⟩,Z2660,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R (R Z5830 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1875,(R Z7579 u94 94),Z1875,Z1875⟩,(R u113 Z2713 113)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4734 u8 8) u72 72),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1225 u8 8),Z6527,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2063,(R Z7738 u94 94),Z2063,Z2063⟩,Z2850⟩,⟨⟨Z579,(R (R Z4869 u8 8) u72 72),Z579,Z579⟩,⟨(R u95 Z1403 95),Z6883,(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u60 (R u43 Z2252 43) 60),(R u107 Z3041 107)⟩,⟨⟨Z992,(R (R Z5401 u62 62) u126 126),Z992,Z992⟩,⟨(R u95 Z1620 95),Z7424,(R u95 Z1620 95),(R u95 Z1620 95)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3739,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1140 70),Z6112,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u45 Z1899 45),Z7622,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2764⟩,⟨⟨Z320,(R (R Z4776 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1252 u72 72),(R Z6590 u94 94),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2100 u72 72),(R Z7780 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2871⟩,⟨⟨(R u45 Z634 45),(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1432 60),(R Z7128 u94 94),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2317 109),(R u60 Z3078 60)⟩,⟨⟨Z1008,(R (R Z5508 u62 62) u126 126),Z1008,Z1008⟩,⟨(R u95 Z1658 95),Z7450,(R u95 Z1658 95),(R u95 Z1658 95)⟩,(R u113 Z2553 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1177,Z6334,Z1177,Z1177⟩,⟨(R u70 Z1982 70),(R Z7654 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2808⟩,⟨⟨Z406,(R (R Z4799 u8 8) u72 72),Z406,Z406⟩,⟨(R u26 Z1314 26),(R Z6784 u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2203,(R Z7796 u94 94),Z2203,Z2203⟩,Z2887⟩,⟨⟨(R u16 Z783 16),Z5023,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1505 95),Z7215,(R u95 Z1505 95),(R u95 Z1505 95)⟩,(R u109 Z2357 109),(R u95 Z3244 95)⟩,⟨⟨Z1030,Z5671,Z1030,Z1030⟩,⟨(R Z1780 u97 97),Z7483,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2603 113),Z3540⟩⟩,⟨⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1193,(R Z6416 u94 94),Z1193,Z1193⟩,⟨Z2035,Z7694,Z2035,Z2035⟩,Z2834⟩,⟨⟨(R u43 Z519 43),(R (R Z4844 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z6827,Z1360,Z1360⟩,(R u107 Z2234 107),(R u60 Z2949 60)⟩,⟨⟨(R Z959 u17 17),(R (R Z5301 u62 62) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u95 Z1604 95),Z7282,(R u95 Z1604 95),(R u95 Z1604 95)⟩,Z2478,Z3284⟩,⟨⟨(R Z1065 u17 17),(R (R Z5752 u62 62) u126 126),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1849,(R Z7534 u94 94),Z1849,Z1849⟩,Z2667,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3684,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1110,(R (R Z5858 u62 62) u126 126),Z1110,Z1110⟩,⟨Z1879,Z7593,Z1879,Z1879⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4741 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1229,Z6552,Z1229,Z1229⟩,⟨Z2077,Z7758,Z2077,Z2077⟩,Z2854⟩,⟨⟨Z594,(R (R Z4875 u8 8) u72 72),Z594,Z594⟩,⟨(R u26 Z1414 26),Z7078,(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u107 Z2273 107),(R Z3047 u124 124)⟩,⟨⟨Z996,(R (R Z5413 u62 62) u126 126),Z996,Z996⟩,⟨(R u95 Z1624 95),Z7430,(R u95 Z1624 95),(R u95 Z1624 95)⟩,(R u49 Z2525 49),Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,Z6182,Z1151,Z1151⟩,⟨(R u109 Z1930 109),Z7627,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2781 u126 126)⟩,⟨⟨(R Z325 u8 8),(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1293,(R Z6598 u94 94),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7784 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2875⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1447,(R Z7140 u94 94),Z1447,Z1447⟩,(R u109 Z2322 109),(R u109 Z3143 109)⟩,⟨⟨Z1018,Z5561,Z1018,Z1018⟩,⟨Z1731,(R Z7455 u94 94),Z1731,Z1731⟩,(R u113 Z2557 113),Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,Z6346,Z1181,Z1181⟩,⟨(R u70 Z1988 70),(R Z7658 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2812⟩,⟨⟨Z455,(R (R Z4806 u8 8) u72 72),Z455,Z455⟩,⟨(R u26 Z1318 26),Z6792,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2212 43),Z7844,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2891⟩,⟨⟨(R u26 Z894 26),Z5042,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1510,Z7238,Z1510,Z1510⟩,(R u109 (R u78 Z2364 78) 109),(R u95 Z3255 95)⟩,⟨⟨Z1034,(R (R Z5691 u62 62) u126 126),Z1034,Z1034⟩,⟨(R u43 Z1789 43),Z7489,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3548⟩⟩,⟨⟨⟨Z182,Z3863,Z182,Z182⟩,⟨Z1203,Z6436,Z1203,Z1203⟩,⟨Z2046,(R Z7702 u94 94),Z2046,Z2046⟩,Z2838⟩,⟨⟨(R u107 Z545 107),(R (R Z4850 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1381 u31 31),Z6845,(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u107 Z2238 107),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z968,Z5333,Z968,Z968⟩,⟨(R u95 Z1608 95),Z7406,(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R Z2485 u80 80),Z3310⟩,⟨⟨Z1077,(R (R Z5777 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1856,(R Z7538 u94 94),Z1856,Z1856⟩,(R Z2676 u124 124),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1124 70),(R (R Z5868 u62 62) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1883,(R Z7599 u94 94),Z1883,Z1883⟩,Z2734⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4746 u8 8) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1236,(R Z6576 u94 94),Z1236,Z1236⟩,⟨Z2083,Z7763,Z2083,Z2083⟩,Z2859⟩,⟨⟨Z607,(R (R (R (R Z4881 u8 8) u62 62) u72 72) u126 126),Z607,Z607⟩,⟨(R u60 Z1420 60),Z7093,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2300 45),(R u60 Z3065 60)⟩,⟨⟨Z1000,Z5423,Z1000,Z1000⟩,⟨(R u16 Z1639 16),Z7434,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u49 Z2529 49),Z3388⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z6300,Z1158,Z1158⟩,⟨Z1955,(R Z7634 u94 94),Z1955,Z1955⟩,(R Z2785 u126 126)⟩,⟨⟨Z344,(R (R Z4789 u8 8) u72 72),Z344,Z344⟩,⟨(R (R Z1305 u81 81) u90 90),Z6694,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2176,(R Z7788 u94 94),Z2176,Z2176⟩,Z2879⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4942,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z7144 u94 94),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u109 Z2326 109),(R u109 Z3151 109)⟩,⟨⟨Z1022,Z5580,Z1022,Z1022⟩,⟨(R Z1756 u33 33),(R Z7459 u94 94),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2576 49),Z3505⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u95 Z1185 95),(R Z6366 u94 94),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2006,Z7679,Z2006,Z2006⟩,Z2818⟩,⟨⟨(R u26 Z479 26),(R (R Z4816 u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1322 26),Z6801,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2225 43),Z7849,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5056 u62 62) u126 126),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u26 Z1524 26),(R Z7248 u94 94),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u45 (R u43 Z2395 43) 45),(R u60 Z3270 60)⟩,⟨⟨Z1038,(R (R Z5703 u62 62) u126 126),Z1038,Z1038⟩,⟨(R u107 Z1819 107),Z7507,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 Z2645 60),Z3574⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3875,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1210,(R Z6458 u94 94),Z1210,Z1210⟩,⟨Z2050,Z7725,Z2050,Z2050⟩,Z2842⟩,⟨⟨(R u107 Z554 107),(R (R Z4858 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u95 Z1387 95),(R Z6851 u94 94),(R u95 Z1387 95),(R u95 Z1387 95)⟩,Z2242,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z983 u81 81),Z5363,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u95 Z1612 95),Z7413,(R u95 Z1612 95),(R u95 Z1612 95)⟩,(R u49 Z2495 49),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z1091 u81 81),(R (R Z5784 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1863,Z7568,Z1863,Z1863⟩,(R Z2680 u124 124),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3652,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1097,(R (R Z5805 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1870,Z7575,Z1870,Z1870⟩,(R u49 Z2700 49)⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1222 u8 8),Z6490,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2057,(R Z7735 u94 94),Z2057,Z2057⟩,Z2847⟩,⟨⟨Z565,(R (R Z4864 u8 8) u72 72),Z565,Z565⟩,⟨Z1395,Z6875,Z1395,Z1395⟩,(R u43 Z2247 43),(R u43 Z3015 43)⟩,⟨⟨Z989,Z5392,Z989,Z989⟩,⟨(R u95 Z1617 95),Z7420,(R u95 Z1617 95),(R u95 Z1617 95)⟩,(R u113 Z2511 113),Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1133 70),Z6001,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R Z7604 u94 94),Z1888,Z1888⟩,(R Z2759 u62 62)⟩,⟨⟨Z300,(R (R Z4773 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1248 u72 72),(R Z6586 u94 94),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2097 u72 72),(R Z7777 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2868⟩,⟨⟨Z615,(R (R Z4890 u8 8) u72 72),Z615,Z615⟩,⟨(R u60 (R u26 Z1428 26) 60),Z7116,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,(R u109 Z2314 109),(R u60 Z3075 60)⟩,⟨⟨Z1005,(R (R Z5492 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u16 Z1645 16),(R Z7444 u94 94),(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u113 Z2550 113),Z3439⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u31 31),(R Z6314 u94 94),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u70 Z1976 70),Z7650,(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2797⟩,⟨⟨(R Z350 u72 72),(R (R Z4795 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1311 26),Z6779,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2198,(R Z7793 u94 94),Z2198,Z2198⟩,Z2884⟩,⟨⟨(R u95 Z764 95),Z5001,(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R Z1488 u31 31),(R Z7193 u94 94),(R Z1488 u31 31),(R Z1488 u31 31)⟩,(R u45 Z2331 45),(R Z3236 u31 31)⟩,⟨⟨Z1027,(R (R Z5661 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1774,Z7480,Z1774,Z1774⟩,(R u49 Z2590 49),Z3524⟩⟩,⟨⟨⟨Z165,Z3835,Z165,Z165⟩,⟨Z1190,Z6406,Z1190,Z1190⟩,⟨Z2025,Z7687,Z2025,Z2025⟩,Z2823⟩,⟨⟨(R u78 Z503 78),(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1327 26),(R Z6820 u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u107 Z2230 107),(R u113 Z2937 113)⟩,⟨⟨Z941,Z5281,Z941,Z941⟩,⟨(R u95 Z1601 95),(R Z7262 u94 94),(R u95 Z1601 95),(R u95 Z1601 95)⟩,Z2435,(R u60 Z3281 60)⟩,⟨⟨Z1044,(R (R Z5741 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1841,Z7530,Z1841,Z1841⟩,Z2661,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,(R (R Z5837 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1876,Z7586,Z1876,Z1876⟩,(R u113 Z2714 113)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4735 u8 8) u72 72),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1226 u8 8),Z6528,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2066,(R Z7739 u94 94),Z2066,Z2066⟩,Z2851⟩,⟨⟨(R u16 Z582 16),(R (R Z4871 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u95 Z1404 95),(R Z7044 u94 94),(R u95 Z1404 95),(R u95 Z1404 95)⟩,(R u107 Z2269 107),(R u107 Z3042 107)⟩,⟨⟨Z993,(R (R Z5406 u62 62) u126 126),Z993,Z993⟩,⟨(R u95 Z1621 95),(R Z7425 u94 94),(R u95 Z1621 95),(R u95 Z1621 95)⟩,Z2522,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3756,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1143 u94 94),Z6118,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1918 109),Z7623,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2772⟩,⟨⟨(R Z321 u8 8),(R (R Z4777 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1253 u72 72),(R Z6594 u94 94),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2101 u72 72),(R Z7781 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2872⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4897 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u60 Z1433 60),Z7136,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2319 109),Z3105⟩,⟨⟨Z1009,(R (R Z5530 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u95 Z1660 95),Z7451,(R u95 Z1660 95),(R u95 Z1660 95)⟩,(R u113 Z2554 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1178,Z6336,Z1178,Z1178⟩,⟨(R u70 Z1984 70),(R Z7655 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2809⟩,⟨⟨Z429,(R (R Z4803 u8 8) u72 72),Z429,Z429⟩,⟨(R u26 Z1315 26),Z6788,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2204,Z7832,Z2204,Z2204⟩,Z2888⟩,⟨⟨(R u16 Z784 16),(R (R Z5027 u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1506 95),(R Z7218 u94 94),(R u95 Z1506 95),(R u95 Z1506 95)⟩,(R u109 (R u78 Z2359 78) 109),(R u95 Z3246 95)⟩,⟨⟨Z1031,(R (R Z5678 u62 62) u126 126),Z1031,Z1031⟩,⟨(R Z1781 u97 97),Z7484,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2604 113),Z3545⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨(R u95 Z1194 95),Z6422,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2038,Z7695,Z2038,Z2038⟩,Z2835⟩,⟨⟨(R u43 Z522 43),(R (R Z4845 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1362,Z6828,Z1362,Z1362⟩,(R u107 Z2235 107),(R u26 Z2956 26)⟩,⟨⟨(R Z960 u17 17),(R (R Z5305 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u95 Z1605 95),Z7398,(R u95 Z1605 95),(R u95 Z1605 95)⟩,Z2482,Z3298⟩,⟨⟨(R Z1068 u17 17),(R (R Z5759 u62 62) u126 126),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1850,(R Z7535 u94 94),Z1850,Z1850⟩,Z2670,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3686,Z35,Z35⟩,⟨Z1113,(R (R Z5862 u62 62) u126 126),Z1113,Z1113⟩,⟨Z1880,Z7595,Z1880,Z1880⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4742 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1231,Z6554,Z1231,Z1231⟩,⟨Z2078,Z7759,Z2078,Z2078⟩,Z2855⟩,⟨⟨Z599,(R (R Z4876 u8 8) u72 72),Z599,Z599⟩,⟨(R u26 Z1416 26),Z7080,(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u107 Z2275 107),(R u60 Z3053 60)⟩,⟨⟨Z997,Z5414,Z997,Z997⟩,⟨Z1625,Z7431,Z1625,Z1625⟩,(R u49 Z2526 49),Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,Z6186,Z1152,Z1152⟩,⟨(R u109 Z1931 109),Z7628,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2782 u126 126)⟩,⟨⟨Z341,(R (R Z4783 u8 8) u72 72),Z341,Z341⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z6599 u94 94),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7785 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2876⟩,⟨⟨(R u109 Z657 109),(R (R Z4935 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1456,(R Z7141 u94 94),Z1456,Z1456⟩,(R u109 Z2323 109),(R u109 Z3145 109)⟩,⟨⟨Z1019,(R (R Z5564 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1742,(R Z7456 u94 94),Z1742,Z1742⟩,(R u113 Z2558 113),Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u95 Z1182 95),Z6348,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨(R u70 Z1989 70),(R Z7659 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2813⟩,⟨⟨Z459,(R (R Z4809 u8 8) u72 72),Z459,Z459⟩,⟨(R u26 Z1319 26),Z6794,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2213 43),Z7845,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2892⟩,⟨⟨(R Z906 u17 17),(R (R Z5045 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1517 u94 94),(R Z7239 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3258⟩,⟨⟨Z1035,(R (R Z5696 u62 62) u126 126),Z1035,Z1035⟩,⟨(R Z1807 u33 33),(R Z7492 u94 94),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u113 Z2617 113),Z3551⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,⟨Z1205,Z6442,Z1205,Z1205⟩,⟨Z2047,(R Z7703 u94 94),Z2047,Z2047⟩,Z2839⟩,⟨⟨(R u107 Z547 107),(R (R Z4854 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1382 u31 31),Z6847,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u107 Z2239 107),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z970,Z5336,Z970,Z970⟩,⟨(R u95 Z1609 95),Z7408,(R u95 Z1609 95),(R u95 Z1609 95)⟩,(R Z2486 u80 80),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z1082,Z5779,Z1082,Z1082⟩,⟨Z1858,Z7558,Z1858,Z1858⟩,Z2677,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R (R Z5871 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1884,(R Z7600 u94 94),Z1884,Z1884⟩,Z2750⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4747 u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1238,(R Z6578 u94 94),Z1238,Z1238⟩,⟨Z2086,Z7764,Z2086,Z2086⟩,Z2860⟩,⟨⟨Z611,(R (R Z4882 u8 8) u72 72),Z611,Z611⟩,⟨Z1421,(R Z7098 u94 94),Z1421,Z1421⟩,(R u45 Z2301 45),(R u60 Z3067 60)⟩,⟨⟨Z1001,Z5425,Z1001,Z1001⟩,⟨(R u16 Z1641 16),(R Z7435 u94 94),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u49 Z2530 49),Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,Z6302,Z1160,Z1160⟩,⟨(R Z1965 u6 6),Z7641,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R Z2786 u126 126)⟩,⟨⟨Z345,(R (R Z4790 u8 8) u72 72),Z345,Z345⟩,⟨(R Z1306 u81 81),Z6698,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2177,(R Z7789 u94 94),Z2177,Z2177⟩,Z2880⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4946,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1464 u124 124),Z7167,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2327 109),(R Z3153 u126 126)⟩,⟨⟨Z1023,(R (R Z5582 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1768,(R Z7460 u94 94),Z1768,Z1768⟩,(R u49 Z2577 49),Z3506⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1186,(R Z6368 u94 94),Z1186,Z1186⟩,⟨Z2017,Z7680,Z2017,Z2017⟩,Z2819⟩,⟨⟨(R u78 Z486 78),(R (R Z4817 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1323 26),Z6803,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2226 107),Z7850,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z932 u81 81),Z5199,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u26 Z1530 26),Z7255,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u109 (R u107 Z2409 107) 109),(R u60 Z3271 60)⟩,⟨⟨Z1039,Z5704,Z1039,Z1039⟩,⟨(R u107 Z1827 107),Z7510,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u60 Z2646 60),Z3575⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,(R Z6460 u94 94),Z1212,Z1212⟩,⟨Z2051,Z7726,Z2051,Z2051⟩,Z2843⟩,⟨⟨(R u107 Z556 107),(R (R Z4859 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1388,(R Z6852 u94 94),Z1388,Z1388⟩,(R u43 Z2243 43),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R Z984 u81 81),Z5378,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u95 Z1613 95),(R Z7414 u94 94),(R u95 Z1613 95),(R u95 Z1613 95)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3317⟩,⟨⟨(R Z1093 u81 81),Z5785,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1864,(R Z7569 u94 94),Z1864,Z1864⟩,Z2681,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29706 ok29706)
