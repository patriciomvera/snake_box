import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s36075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 1062940778772791334) (lf 57349)) (node (lf 26940786647049) (lf 112161729380376) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 927847081589604398) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608430249) (lf 87970057519112) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994347) (lf 7527028273677414498334) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062962225558880396) (lf 8265042167208377647162) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960177) (lf 6272532573176966791180) (lf 16040960177) (lf 16040960177))) (node (node (lf 10134659219) (lf 819747502097350696) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 94569274654760) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 116009886015530) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466033208) (lf 6789203537927871021070) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 927847087293972544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 112161729380398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 950357389721616432) (lf 942183) (lf 942183)) (node (lf 141304224555201) (lf 855781796473192498) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1153055656434892842) (lf 1335435)) (node (lf 101716168335497) (lf 864791188308672536) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1117005965339246638) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 6494001586253917896712) (lf 8255266859) (lf 8255266859))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 819741997224280094) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510207049) (lf 7527172407557188288576) (lf 6510207049) (lf 6510207049)) (node (lf 8255332403) (lf 140748226920460) (lf 8255332403) (lf 8255332403))) (node (node (lf 2080579607) (lf 112163273670732) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925142) (lf 927833887449923624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 950360685840629772) (lf 761939) (lf 761939)) (node (lf 16980599027) (lf 1044923084413141012) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 1135017068199903304) (lf 319523) (lf 319523)) (node (lf 34638307647519) (lf 927843789363068986) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990819) (lf 1044951124375568440) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 134151156957244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 1062947375842558002) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 900825483422728216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296258756) (lf 8265006136212335362102) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1639370194860933196) (lf 7010555456314998652936) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 13758734477) (lf 102265520603160) (lf 13758734477) (lf 13758734477)) (node (lf 11289920813158002606098) (lf 9297978755151535980574) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 7600977402648716738632) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 1153022669072302092) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573028832560971784) (lf 107215269134382) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511308769138242404392) (lf 7822257249148155150376) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810525) (lf 116008409333780) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 1071946882005975076) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369314469) (lf 1135023667417153620) (lf 15369314469) (lf 15369314469)) (node (lf 35738222010417) (lf 1008918478260535372) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 140751649882174) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 1153012775078117412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 1062957271447273532) (lf 10134560903)) (node (lf 97318390292621) (lf 1135019264605519896) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 9298086854736732602422) (lf 13893197963) (lf 13893197963)) (node (lf 9298226494919463764140) (lf 1044909887320457224) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739465) (lf 819744752982736926) (lf 1006739465) (lf 1006739465)) (node (lf 16443138197) (lf 9150485867354883948574) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 9150512914241415659596) (lf 581655) (lf 581655)) (node (lf 8121147495) (lf 792721504877281294) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 864793393975787578) (lf 10403094669) (lf 10403094669)) (node (lf 33539064487963) (lf 7600977385056530694184) (lf 33539064487963) (lf 33539064487963)) (node (lf 2072797) (lf 950360687585460262) (lf 2072797) (lf 2072797)) (node (lf 140753999085758) (lf 855777398426681386) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1035927981128999074) (lf 1116979577059786776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1153027620231119024) (lf 918834384642424878) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 6051171642093026263048) (lf 15638257831) (lf 15638257831)) (node (lf 3457321) (lf 1098968476816998436) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 6789194546121779052586) (lf 155659)) (node (lf 57727112224777) (lf 136350985551896) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 918844280247222318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835899593) (lf 1062937482117349384) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812293645844612) (lf 3482023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189316623) (lf 9150341752166807830558) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 7822338323837052616762) (lf 1695823) (lf 1695823)) (node (lf 17248919785) (lf 8559928838321111941132) (lf 17248919785) (lf 17248919785))) (node (node (lf 1220629) (lf 927848736896958504) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 900814494748966952) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288921) (lf 950357387037261832) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283625) (lf 1153022669206519822) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014031999119) (lf 1008911880586788928) (lf 105014031999119) (lf 105014031999119)) (node (lf 173731159187514) (lf 136350985551918) (lf 173731159187514) (lf 173731159187514)) (node (lf 1892581) (lf 1062965522348212272) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 855785095008075832) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7010591507102250238000) (lf 872488965)) (node (lf 97318121808009) (lf 954863182198259736) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 1117015860944044078) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 918821190502826014) (lf 4362477615) (lf 4362477615)) (node (lf 630857) (lf 9150485886046581620800) (lf 630857) (lf 630857)) (node (lf 16846315699) (lf 8560036924712169029644) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 123156846370912) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 6863008542915004121128) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1098994316951322636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 1062930883168141332) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 954875284275494988) (lf 1368227) (lf 1368227)) (node (lf 106115691372703) (lf 1135009372222488634) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 140749837066296) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 140750643003460) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 882806686598266936) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 1116998268757737496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044953874296258696) (lf 7600959378354602573878) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726061) (lf 6789203534629336137736) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154239499) (lf 109964249595928) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 7600896314765679738910) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 9298077857433082495048) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104933028069) (lf 1071933684510588940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959676955) (lf 136350381572142) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719529) (lf 7379562412976084877352) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 116009886548010) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 801732003874881574) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 1135030264486920288) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 1008919577772163150) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 1099005866588143720) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 792723698397610020) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 1071984262045827132) (lf 11208351879)) (node (lf 130303739125901) (lf 1135020364117164056) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315497029) (lf 9298167919530025418806) (lf 7315497029) (lf 7315497029)) (node (lf 13503516619794991923246) (lf 140746615652360) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 122889) (lf 900827138461597726) (lf 122889) (lf 122889)) (node (lf 16443023509) (lf 8265060166213724373022) (lf 16443023509) (lf 16443023509)) (node (lf 1777863) (lf 9298113888429124780108) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 1044923084010487822) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832279693) (lf 918836589504331834) (lf 14832279693) (lf 14832279693)) (node (lf 94905178124558541550600218) (lf 9298077839840896450600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 1098994318696153126) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 140748898172970) (lf 17249050849) (lf 17249050849))) (node (node (lf 1384489) (lf 819747494782369816) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1116992771199516718) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 639585917903945736) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 8707628905994274553894) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1153019372550635562) (lf 1204357)) (node (lf 57728185999369) (lf 109955994992664) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 1117002666804314158) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016041) (lf 6125057697579801018376) (lf 16712016041) (lf 16712016041))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 837764099294576670) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855776895174) (lf 8265069188806141919290) (lf 130855776895174) (lf 130855776895174)) (node (lf 140753462198504) (lf 792721504743063564) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1243039678052057092) (lf 11544059950) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 1008900885806055464) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 116007604027400) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360888) (lf 140747018305550) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 855771900802154638) (lf 918844288233209928) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738356244527) (lf 918834391085056054) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876131) (lf 116010422599730) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 1071957877122252856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 882802288551755824) (lf 1409392645)) (node (lf 128104447385737) (lf 864793387331960856) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028745) (lf 7379535399074901999670) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 6789167505832317108232) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686313) (lf 1134993975837835294) (lf 11879686313) (lf 11879686313)) (node (lf 696403) (lf 8265060184905422045248) (lf 696403) (lf 696403)) (node (lf 66528306159701) (lf 792710504258076684) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 136352529481848) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 7600878305864728363048) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 950356287928270862) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 765702107344224292) (lf 2072701) (lf 2072701))) (node (node (lf 1315073083908046852) (lf 1135019267223158860) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12819325111) (lf 1008911881190768704) (lf 12819325111) (lf 12819325111)) (node (lf 7315693605) (lf 127557509644348) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 140753058922600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3318163) (lf 140749836877880) (lf 1105927)) (node (lf 102815948431499) (lf 954873077803057176) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181279307) (lf 9298059833138968330294) (lf 7181279307) (lf 7181279307)) (node (lf 15906676941) (lf 7231952413996934955016) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863667727) (lf 116561319460888) (lf 43433863667727) (lf 43433863667727)) (node (lf 133603213631667) (lf 9297996769550045495326) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 9298086864632337252424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 1153029266142167052) (lf 16712114389) (lf 16712114389))) (node (node (lf 1532059) (lf 900819991971561526) (lf 1532059) (lf 1532059)) (node (lf 16711688377) (lf 8265006128515753967656) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 17181179987) (lf 15101305037) (lf 15101305037)) (node (lf 17249034431) (lf 1044926383753330726) (lf 17249034431) (lf 17249034431))) (node (node (lf 88859811120685952419553314) (lf 86864505847832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744825) (lf 1117009267364134996) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 720652915320127496) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 1153019372147982372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 140753326932028) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1117015860944044056) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 7600923351756606799930) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 1153025967338799112) (lf 16040943823) (lf 16040943823))) (node (node (lf 401421) (lf 1008895937332641822) (lf 401421) (lf 401421)) (node (lf 134152365310100) (lf 9150512888952648220702) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023635) (lf 8265096221399022469198) (lf 2023635) (lf 2023635)) (node (lf 2023655) (lf 1153011674090078222) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735308) (lf 1008908582051905594) (lf 120957017735308) (lf 120957017735308)) (node (lf 138001528610987) (lf 8265096200508301541416) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709823844512) (lf 116009885728810) (lf 123709823844512) (lf 123709823844512)) (node (lf 17249018049) (lf 855780696961564720) (lf 17249018049) (lf 17249018049))) (node (node (lf 57727112241189) (lf 954855485616750616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 918836583665713198) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 6789068426640514777096) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211569) (lf 7010555472807673069606) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1062942977796046890) (lf 1204359)) (node (lf 92919941079177) (lf 123151745138712) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 1008918473160097838) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 738665109706276872) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3424633) (lf 5033271307) (lf 5033271307)) (node (lf 34637770743823) (lf 954857689606422558) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071970524325265550) (lf 9298113878533520130106) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140753462165680) (lf 855771899526365196) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14295408773) (lf 107214867365946) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 837761893560336424) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 950350790235832332) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 1153055654555844622) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 123708011454623) (lf 954873085252239432) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356146207) (lf 1116992774689718326) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 1098994319501459506) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 107762877497404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 140749300006960) (lf 4630683653)) (node (lf 128105521160329) (lf 954865381221548056) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 9150422830154240180278) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 9002776794681489833992) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 11544059928) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 7527091324072197799966) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 8265069192104676802624) (lf 1990867) (lf 1990867)) (node (lf 13724936103172250681444) (lf 1153019370537369612) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573011789929414664) (lf 138551552737404) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023593) (lf 9297978760649094119464) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056395) (lf 950367283044712462) (lf 2056395) (lf 2056395)) (node (lf 68726792364093) (lf 90170691387428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11611218085) (lf 1117005970372755534) (lf 11611218085) (lf 11611218085)) (node (lf 1581121) (lf 1008916279237279816) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 17180549180) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 6494001601647080685604) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1153055657374416952) (lf 2617368583)) (node (lf 1053944578930204834) (lf 927853678659469336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893214411) (lf 9150503894947532996662) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 9002839845076273135624) (lf 15906480301) (lf 15906480301))) (node (node (lf 927828394254614662) (lf 136352529055768) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416606357) (lf 8265006123018195828766) (lf 12416606357) (lf 12416606357)) (node (lf 974937) (lf 9298167929425630068808) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 1153051256375050252) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 1008906383028650038) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 7600959370658021179432) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 116009483075620) (lf 16980353237) (lf 16980353237)) (node (lf 16577847487) (lf 140748629737510) (lf 16577847487) (lf 16577847487))) (node (node (lf 127005875314855) (lf 918821190502694936) (lf 127005875314855) (lf 127005875314855)) (node (lf 141300197695665) (lf 1135043457082949752) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 7010393326728413020168) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 882795691481989156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899151881) (lf 3260781) (lf 8560172060188781084734) (lf 4899151881)) (node (lf 1062946280693907596) (lf 756691601904173086) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 9298023806540972556346) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 1153051256106614792) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 1134996726899245086) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 9298113863140357341214) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023575) (lf 9150593983432754987092) (lf 2023575) (lf 2023575)) (node (lf 66528440393833) (lf 765690006005432334) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960965571011592206) (lf 1135014320964337722) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078634) (lf 9298275998224501112872) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 1062965521945559082) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 1071953479075741744) (lf 17249050873) (lf 17249050873))) (node (node (lf 31338833174537) (lf 11543101464) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734143692805) (lf 1116994970222805038) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257865) (lf 765699906710355976) (lf 15638257865) (lf 15638257865)) (node (lf 3277107) (lf 8560118003799113007142) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 1071947978161750054) (lf 90117)) (node (lf 57727649128485) (lf 113261241024536) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377215173) (lf 954868679756480558) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016101) (lf 855771899257929736) (lf 16712016101) (lf 16712016101))) (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189349391) (lf 7600815249972386922526) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 9150485882748046737466) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248936169) (lf 6493893502061884063756) (lf 17248936169) (lf 17248936169))) (node (node (lf 12013707411) (lf 878301994170105896) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 819749701456150568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 116010825539640) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 1153019370671587342) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357582479) (lf 927848738507571264) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 113261241024558) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 950360688256548912) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 1044932980823097394) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3547567) (lf 6789203556619568693296) (lf 1597579)) (node (lf 128105521160359) (lf 900819985864507416) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 1135020364117164078) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 6789149491433807593480) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 837756396002197534) (lf 1450033) (lf 1450033)) (node (lf 647241) (lf 7600959383852160712768) (lf 647241) (lf 647241)) (node (lf 16577896691) (lf 738667308729532428) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 116559776604244) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 1008898681950552104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 116007872462860) (lf 761883) (lf 761883)) (node (lf 16980599019) (lf 140748226986004) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 1135017070347386952) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 954865387127341114) (lf 106115691405495) (lf 106115691405495)) (node (lf 8929278100447367282850) (lf 1062965522885083192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 17181179964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 140749434224690) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 918839882200645656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 972888033719779464) (lf 9150449851752004452406) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788191944845590604) (lf 7231916385199915925512) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891447050372) (lf 107214866432024) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920815357025861650) (lf 7084387480700872769566) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726248130400632900) (lf 7822338331533634011208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 855760899175579660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 113262784528430) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8264979106917989695528) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 1062965520469164052) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606975724) (lf 140748495519780) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11611185285) (lf 1117015863829921888) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 1117004869317623884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1062965523690389572) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 765702100633337892) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 1071964470836232252) (lf 11208302727)) (node (lf 130304007577771) (lf 954876376337989656) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1062924286098374664) (lf 1957999) (lf 1957999))) (node (node (lf 3288457229) (lf 878301993499017246) (lf 3288457229) (lf 3288457229)) (node (lf 12416491669) (lf 9298059819944828796958) (lf 12416491669) (lf 12416491669)) (node (lf 974871) (lf 9298086866831360507980) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 828750301896310798) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805747853) (lf 878307492936286266) (lf 10805747853) (lf 10805747853)) (node (lf 67624059232307) (lf 7822338313941447966760) (lf 67624059232307) (lf 67624059232307)) (node (lf 794719) (lf 116009617293350) (lf 794719) (lf 794719)) (node (lf 137455464202430) (lf 1044928582776586282) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1035920284480454790) (lf 1134993975837704216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1153027620231119008) (lf 927841584031383598) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577847527) (lf 6124958618387998687240) (lf 16577847527) (lf 16577847527)) (node (lf 3162411) (lf 140748494700580) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 792726996932493354) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 138550008840216) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 927851479636181038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899561) (lf 1071944681372106760) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 900812293645844612) (lf 3195253) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060967) (lf 9297915704756752678942) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731087) (lf 8265060181606887161914) (lf 7449731087) (lf 7449731087)) (node (lf 15906709681) (lf 1152999579327774732) (lf 15906709681) (lf 15906709681))) (node (node (lf 46730922074131) (lf 1008898686447255592) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957927) (lf 918828893258481704) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 828737103797354504) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283577) (lf 1044913185855340558) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 720663361889681550) (lf 1008911876090257472) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 173731159212093) (lf 138550008840238) (lf 173731159212093) (lf 173731159212093)) (node (lf 1925349) (lf 1098994319367241776) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 882806692772347960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8560118009296671146032) (lf 1409359877)) (node (lf 128104984289445) (lf 1008906378532012056) (lf 128104984289445) (lf 128104984289445)) (node (lf 7047028805) (lf 1135030259721961518) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 9002758780282980319240) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 4362477609) (lf 927828389891784734) (lf 4362477609) (lf 4362477609)) (node (lf 794701) (lf 9298059838636526469184) (lf 794701) (lf 794701)) (node (lf 9224480056519836713138) (lf 1153012773467504652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 123156845822019) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 7084369471799921393704) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 140751649472524) (lf 1810643) (lf 1810643)) (node (lf 2056379) (lf 1071938082557100052) (lf 2056379) (lf 2056379))) (node (node (lf 1400995) (lf 1008918477656555596) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 900825490133680192) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 140751649833016) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 1062977066146562152) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 1044936275599523896) (lf 11074183301)) (node (lf 10994736881380318601250) (lf 1135012667535654936) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1044953874296242312) (lf 7822320307239519846454) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639725) (lf 1153019370268934152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154370575) (lf 112163272884248) (lf 3154370575) (lf 3154370575)) (node (lf 12550824083) (lf 7822257243650597011486) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 7822347338732888768584) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 140746884087820) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302683) (lf 138549404860462) (lf 1302683) (lf 1302683)) (node (lf 136902151184567) (lf 7527136365566029725736) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369941) (lf 116010289201200) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204256988) (lf 828753601639153702) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 30239724216359) (lf 1135043458626453624) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187618913452080) (lf 1117005968829251662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 1099008065611399276) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 7010555471708161441828) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 140753058463804) (lf 13355835527)) (node (lf 97318390243469) (lf 1008922871206674456) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 9298276005921082507318) (lf 5167947789) (lf 5167947789)) (node (lf 1648378493627121710) (lf 7231979435594699227144) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 401423) (lf 918841536971112478) (lf 401423) (lf 401423)) (node (lf 101167016476820) (lf 9150503881753393463326) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023641) (lf 9150593979034708475980) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 1071944681774759950) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971266199692) (lf 918841538850160698) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124557991190806554) (lf 8265069178910537269288) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457348696) (lf 950356289807319082) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249050817) (lf 801737501433020464) (lf 17249050817) (lf 17249050817))) (node (node (lf 26940786663461) (lf 837761893560287256) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 1135007169977434158) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 7010402333927667777544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 6567833615037838524454) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 828755793951522858) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 112155286683672) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 1135017065582231598) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 6272631650169745866760) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743847) (lf 900814494077878302) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813011087502) (lf 9150512904345811009594) (lf 113813011087502) (lf 113813011087502)) (node (lf 1153052362330144944) (lf 801728703997820940) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1220755) (lf 100067102187574) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 1116987276863143976) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1062965519663857672) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 9002866869972572291086) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 855771350710796430) (lf 927851485340483656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356244511) (lf 927841590339813430) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 950367285460631602) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1098979474886524984) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 1044931877553012784) (lf 2483134469)) (node (lf 101716705222793) (lf 900822184887795736) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147973) (lf 7527109351664846848054) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 765686707470549000) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 6863008537417445982238) (lf 12953460909) (lf 12953460909)) (node (lf 679955) (lf 9150503900445091135552) (lf 679955) (lf 679955)) (node (lf 68727597867109) (lf 1153018271025725452) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 819742003734659206) (lf 138550008840227) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279136297) (lf 7822239234749645635624) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 950357387439915022) (lf 1728715) (lf 1728715)) (node (lf 68727732084797) (lf 792723705108496420) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1315106069458231330) (lf 1135019269370642508) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12819325087) (lf 918844286689706056) (lf 12819325087) (lf 12819325087)) (node (lf 7852564549) (lf 129756532932668) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 140753327358060) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1153025970560024632) (lf 1006706695)) (node (lf 129205167038635) (lf 1008916274136809496) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181295691) (lf 7600977392753112088630) (lf 7181295691) (lf 7181295691)) (node (lf 15906676909) (lf 8560117987306438590472) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124955787) (lf 123156241842200) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213598867) (lf 7379562407478526738462) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 8265096218100487585864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 8707908114877520871436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671579283) (lf 918841538581725238) (lf 10671579283) (lf 10671579283)) (node (lf 16711622825) (lf 9150449844055423057960) (lf 16711622825) (lf 16711622825)) (node (lf 16980386013) (lf 17181597856) (lf 16980386013) (lf 16980386013)) (node (lf 17249001663) (lf 1062940782262845478) (lf 17249001663) (lf 17249001663))) (node (node (lf 88859811084653856798556166) (lf 819741997224149016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691323553) (lf 1135023665873649748) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274567) (lf 6493884492663606050824) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 828752495416639524) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1099009158747635772) (lf 1122313)) (node (lf 792728653582860428) (lf 1135030259721961496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 7822284280641524072506) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 1153029265873731592) (lf 1958119) (lf 1958119))) (node (node (lf 401417) (lf 1008893184392585246) (lf 401417) (lf 401417)) (node (lf 134152767963284) (lf 9298086841542593069086) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728663) (lf 9150593980134220103758) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 6789149494732342476814) (lf 2023607) (lf 2023607))) (node (node (lf 120956615032972) (lf 1008913531397734458) (lf 120956615032972) (lf 120956615032972)) (node (lf 102816351084699) (lf 9150539916047970631720) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214430691488) (lf 950363986388828202) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 2105569) (lf 882802294725836848) (lf 2105569) (lf 2105569))) (node (node (lf 31339370061863) (lf 1008898681950502936) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 927843783054671918) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 1153002877594271752) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162419) (lf 8560081975002093977638) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1071950177185005610) (lf 1335431)) (node (lf 101716705222823) (lf 136347495284760) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490512007) (lf 1117004865827602478) (lf 13490512007) (lf 13490512007)) (node (lf 7315742795) (lf 8560027915313891016712) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 1008900885134966814) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302231113) (lf 9150593969139103825978) (lf 5302231113) (lf 5302231113)) (node (lf 140753327947952) (lf 1044923083876270092) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 1745045) (lf 109962706837576) (lf 1745045) (lf 1745045)) (node (lf 135802505322663) (lf 864783491727212584) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 950352989259120652) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 747685509006147604) (lf 2056315) (lf 2056315))) (node (node (lf 15101075617) (lf 1008916278633300040) (lf 15101075617) (lf 15101075617)) (node (lf 34638576148527) (lf 1135007173199233078) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925315) (lf 140751649783858) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 127554087092284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 1153025970023153712) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 1008908577555300376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 9297996782744185028662) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792478797) (lf 1153014972222357512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 13087637528) (lf 112711552835723) (lf 112711552835723)) (node (lf 63225878470707) (lf 7822239229252087496734) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728659) (lf 8265096213702441074752) (lf 1728659) (lf 1728659)) (node (lf 13724936101522781798484) (lf 828739301277106188) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573028832560988180) (lf 107214597963822) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023577) (lf 7084387486198430908456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1663131) (lf 1098994317085540366) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 882795697656070180) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 1135020368882270286) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356260921) (lf 1117002670294368328) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443580645) (lf 17181597756) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 6789149506826970382372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1062953972912341052) (lf 4764852231)) (node (lf 1053936882281627786) (lf 954875276826345496) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 9298077847537477845046) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1153022668803866632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113259295359110) (lf 94568940027934) (lf 113259295359110) (lf 113259295359110)) (node (lf 16443187379) (lf 7600959365160463040542) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 9298276015816687157320) (lf 729111) (lf 729111)) (node (lf 9298276040563618513108) (lf 738678309348737038) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399027) (lf 8265042157312772997160) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810645) (lf 950352991003951142) (lf 1810645) (lf 1810645)) (node (lf 140754267586798) (lf 792727003643379754) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 127004935774343) (lf 927828389891653656) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197695649) (lf 837769590141796398) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040927463) (lf 8559919828922833928200) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 1044925280483246116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899282953) (lf 3309933) (lf 1153051260133146692) (lf 4899282953)) (node (lf 1062944631225090188) (lf 6715371534432717832222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629901) (lf 7527172404258653405242) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 9003083039456151584776) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 1135014319085289502) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 9150593953745941037086) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004269683425430) (lf 9298167936022699835476) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 66528306077753) (lf 792711603769704462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 900827140743299136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372998078618) (lf 100067101294638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 1071972721200316458) (lf 876645) (lf 876645)) (node (lf 141304224751841) (lf 1098975076840013872) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57728185999399) (lf 100067101294616) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 1135009369000722478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 792721504474628104) (lf 15638257833) (lf 15638257833)) (node (lf 3309875) (lf 1153022670817132582) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 140748628918310) (lf 90119)) (node (lf 31338833158153) (lf 116559775957016) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 1008911876090232878) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 882793497022201864) (lf 15638241481) (lf 15638241481))) (node (node (lf 92368171745412) (lf 3285391) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026184060971) (lf 7822176178857304195102) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 9298059835337991585850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927409) (lf 639588116927201292) (lf 16040927409) (lf 16040927409))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 837764099965665320) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385241) (lf 950352988990685192) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543862660726840) (lf 828740400788733966) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014166282391) (lf 954870336271843392) (lf 105014166282391) (lf 105014166282391)) (node (lf 173727132655674) (lf 116559775957038) (lf 173727132655674) (lf 173727132655674)) (node (lf 942147) (lf 116010288382000) (lf 942147) (lf 942147)) (node (lf 17249018049) (lf 140749435043890) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1153019372953288752) (lf 1597587)) (node (lf 128104447402121) (lf 918834384642424856) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 1008922871206674478) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 747672308961034248) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622121) (lf 864777994169073694) (lf 35737416622121) (lf 35737416622121)) (node (lf 794703) (lf 7822320312737077985344) (lf 794703) (lf 794703)) (node (lf 16846332147) (lf 1153011673955860492) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563219) (lf 116561320181844) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 1116985074618056744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 950367282910494732) (lf 680011) (lf 680011)) (node (lf 16980598971) (lf 738671706776043540) (lf 16980598971) (lf 16980598971))) (node (node (lf 417827) (lf 927853686511222860) (lf 417827) (lf 417827)) (node (lf 106115691405471) (lf 1008908582655885370) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315726437) (lf 1071972722139840568) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 1098982773421408318) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 1153025970157371442) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 954868679756480536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044945627757707400) (lf 9298023804341949300790) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441399468108) (lf 8560081958509419560968) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 1171471) (lf 107215269134360) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 7379535385880762466334) (lf 12550856883) (lf 12550856883)) (node (lf 102762089264516544363790356) (lf 8265060189303468556360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549875) (lf 1044912086343712780) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080595987) (lf 123156241842222) (lf 2080595987) (lf 2080595987)) (node (lf 12416639145) (lf 9150422822457658785832) (lf 12416639145) (lf 12416639145)) (node (lf 6510321741) (lf 1098994317488193556) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975708) (lf 765703206855852070) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15369347237) (lf 1117015865977405536) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702584) (lf 1135019267827138636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 1098994320709419076) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 1153014974101405732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 140750642249788) (lf 13355786375)) (node (lf 95119232770189) (lf 1008919572671741976) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 9298113876334496874550) (lf 1679437) (lf 1679437)) (node (lf 1648378493627318350) (lf 1071931485487333384) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 122893) (lf 837759151492251678) (lf 122893) (lf 122893)) (node (lf 16443187365) (lf 7600977379558972555294) (lf 16443187365) (lf 16443187365)) (node (lf 103367511432038938879508502) (lf 8265096220299510841420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 87970460172302) (lf 16712130803) (lf 16712130803))) (node (node (lf 14832378005) (lf 900822190994817082) (lf 14832378005) (lf 14832378005)) (node (lf 34638576115755) (lf 8265060171711282511912) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 950367284655325222) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 1071950180540858410) (lf 17249050873) (lf 17249050873))) (node (node (lf 8486322021408760414342) (lf 94569274605592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231053472) (lf 954863182198259758) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911015) (lf 6493893499862860808200) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 6494019617145101828134) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1153018273038991402) (lf 1106053)) (node (lf 57728186064937) (lf 100059182383128) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 954873077803057198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474212521) (lf 1098966279136378888) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 109962438189190) (lf 3228021) (lf 109962438189190) (lf 109962438189190)) (node (lf 34637904994319) (lf 94568603566110) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 9150503897146556252218) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248919729) (lf 8559955859918876213260) (lf 17248919729) (lf 17248919729))) (node (node (lf 46730922074117) (lf 1008913530189774888) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091751) (lf 927836092513239080) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 950360685572194312) (lf 5973286937) (lf 5973286937)) (node (lf 141303956185273) (lf 1062927584633257998) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 855771900802187414) (lf 1008913531800387648) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1564735) (lf 837769597792239670) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 140751649767472) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 1044936279357980728) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 1153022671488221232) (lf 2483101701)) (node (lf 101716168319113) (lf 1116992771199516696) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899512329) (lf 1135043453861691438) (lf 4899512329) (lf 4899512329)) (node (lf 16846282987) (lf 1153012773199069192) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 1369129474381430824) (lf 1008893184392413214) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 794697) (lf 7600977398250670227520) (lf 794697) (lf 794697)) (node (lf 2007157) (lf 8560054939110678544396) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 123158389948512) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 7379517376979811090472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 950340894765252622) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 140747420958740) (lf 16846315707) (lf 16846315707))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 918839888643194944) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 140749837164600) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 1071984265401319528) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 1062950674377441336) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 918844280247222296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1663051) (lf 8265042165009354391606) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 828737102253850632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301854223) (lf 113262784528408) (lf 5301854223) (lf 5301854223)) (node (lf 16308986035) (lf 8264979101420431556638) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406084) (lf 8265069196502723313736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980582645) (lf 8560145011103226118156) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269907) (lf 837769597188259894) (lf 1269907) (lf 1269907)) (node (lf 136901614297257) (lf 7600923341861002149928) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369933) (lf 116010826072120) (lf 8389369933) (lf 8389369933)) (node (lf 17249034487) (lf 91270203015206) (lf 17249034487) (lf 17249034487))) (node (node (lf 56628540203047) (lf 756691601501437976) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 1135020367338766414) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041038983332) (lf 140753327775852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178789) (lf 8560081973902582349860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 1071986461069115452) (lf 11208417415)) (node (lf 130304007577765) (lf 1117009263874179096) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315496973) (lf 7379562422871689527354) (lf 7315496973) (lf 7315496973)) (node (lf 1648378493358686254) (lf 8560145008904202862600) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3288440841) (lf 927848736225869854) (lf 3288440841) (lf 3288440841)) (node (lf 134152768077988) (lf 9298077834343338311710) (lf 134152768077988) (lf 134152768077988)) (node (lf 1777815) (lf 9298167931624653324364) (lf 1777815) (lf 1777815)) (node (lf 2023667) (lf 140748226936846) (lf 2023667) (lf 2023667))) (node (node (lf 990879889287708812) (lf 927848738104918074) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015911276715) (lf 9150512894450206359592) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345441441) (lf 950357389318963242) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105593) (lf 828759099197292592) (lf 2105593) (lf 2105593))) (node (node (lf 31338833174565) (lf 864783491727163416) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 864793387331960878) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8559928836122088685576) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 6789194543922755797030) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1153022671085568042) (lf 1597573)) (node (lf 97318121824421) (lf 113254932529176) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 927853678659469358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835670185) (lf 6493992579054663139336) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 918828892587393054) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855776895118) (lf 9298086856935755857978) (lf 130855776895118) (lf 130855776895118)) (node (lf 130857723297968) (lf 828750301762093068) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14295408787) (lf 107214598930486) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 1135001675372658728) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 1098994316682887176) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 1153025967741452302) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329823) (lf 927851487487967304) (lf 12953329823) (lf 12953329823)) (node (lf 35738356211759) (lf 954863188104085558) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 1044951123972915250) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 140749837697080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 1062946276330930224) (lf 4630618117)) (node (lf 128105521225897) (lf 918836583665713176) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 7822257256844736544822) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 7010528434717234380808) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006482449645572) (lf 89620801110040) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12953460905) (lf 7084369466302363254814) (lf 12953460905) (lf 12953460905)) (node (lf 1745107) (lf 9298077853035035983936) (lf 1745107) (lf 1745107)) (node (lf 68727597867093) (lf 6789203536828359393292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 138550009159804) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 8264961092519480180776) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056403) (lf 950360685974847502) (lf 2056403) (lf 2056403)) (node (lf 68727732019261) (lf 801730904363253796) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10773348921001831055364) (lf 954876383787122766) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819292319) (lf 927851485944463432) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 130856044576828) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 140753461575790) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1153029269094957112) (lf 2617319431)) (node (lf 129204227498123) (lf 1117002666804314136) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302214667) (lf 7822338321638029361206) (lf 5302214667) (lf 5302214667)) (node (lf 16980484301) (lf 8707691939896383438856) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124955783) (lf 123158389325848) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061901273685835922) (lf 7527136360068471586846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 9298113886230101524552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 8781695091172493295628) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671579275) (lf 927848737836482614) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184553) (lf 9298023796645367906344) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843421) (lf 17181179999) (lf 1843421) (lf 1843421)) (node (lf 17248936127) (lf 1071947981517602854) (lf 17248936127) (lf 17248936127))) (node (node (lf 88859811120682653817520134) (lf 837756396002066456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744801) (lf 1117015864433901664) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274535) (lf 6789032397843495747592) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560118002699601379364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677795335) (lf 3195245) (lf 140753461166140) (lf 1677795335)) (node (lf 1062946280693907620) (lf 1135043453861691416) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 8265006138411358617658) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 9003056017858387312648) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225005487863463944) (lf 1008913529518686238) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 9298167932724164952142) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 747675607495917582) (lf 16577781943) (lf 16577781943))) (node (node (lf 120957017686156) (lf 1116994973108994106) (lf 120957017686156) (lf 120957017686156)) (node (lf 138001260109995) (lf 9150593959243499175976) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752589652128) (lf 950367284923760682) (lf 140752589652128) (lf 140752589652128)) (node (lf 2105537) (lf 1044931881311469616) (lf 2105537) (lf 2105537))) (node (node (lf 26940786663433) (lf 1116985074618007576) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 954865381221548078) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 738678308946083848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195187) (lf 1153018272770555942) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 140748897353770) (lf 1597575)) (node (lf 97318121824393) (lf 138546786975768) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 1135019264605519918) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1153011673687425032) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885902347) (lf 3473785) (lf 2885902347) (lf 2885902347)) (node (lf 61026049810447) (lf 1116987276192055326) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510207053) (lf 9298167921729048674362) (lf 6510207053) (lf 6510207053)) (node (lf 1990771) (lf 1071944681640542220) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 109964250415176) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 900812289283047464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554312) (lf 950356287794053132) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 8389615675) (lf 792721505279934484) (lf 8389615675) (lf 8389615675))) (node (node (lf 123158188531870) (lf 1008916280780783688) (lf 123158188531870) (lf 123158188531870)) (node (lf 34638576148511) (lf 900822191598796858) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 116010825252920) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 129753110380604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8560172052492199690288) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 1116994970222805016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 7379562420672666271798) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 6789194527430081380360) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11610988677) (lf 100066497314840) (lf 11610988677) (lf 11610988677)) (node (lf 11289668611578869858322) (lf 8264961087021922041886) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 7231952416195958210572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252196339615170568) (lf 102265520603182) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 7379535391378320605224) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056347) (lf 950352989795991572) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675216444) (lf 1044925284241702948) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692598437) (lf 1008922877850550356) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260913) (lf 1135017068803883080) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 17180647484) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 747687702123823140) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 140750239547452) (lf 4765048839)) (node (lf 1053944578863022218) (lf 1008918473160097816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980235) (lf 8265069186607118663734) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 855758700152324104) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113260302033034) (lf 107213927727134) (lf 113260302033034) (lf 113260302033034)) (node (lf 12013838485) (lf 7822320294045380313118) (lf 12013838485) (lf 12013838485)) (node (lf 974931) (lf 7822347340931912024140) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 747685508603494414) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 1116999922186387510) (lf 10805797013) (lf 10805797013)) (node (lf 34638710399019) (lf 9150485872852442087464) (lf 34638710399019) (lf 34638710399019)) (node (lf 16980353229) (lf 950356289538883622) (lf 16980353229) (lf 16980353229)) (node (lf 140754267586750) (lf 801734202898137130) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 127005875298439) (lf 954849988058529816) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197630113) (lf 864791188308672558) (lf 141300197630113) (lf 141300197630113)) (node (lf 16577798375) (lf 1152998479547695112) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 1062939679261163556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 6862945487022662680606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062970472097464516) (lf 7600959380553625829434) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960233) (lf 1153055654153191432) (lf 16040960233) (lf 16040960233))) (node (node (lf 3422740499) (lf 94569275613224) (lf 3422740499) (lf 3422740499)) (node (lf 34638307680295) (lf 9298167906335885885470) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 9298276022413756923988) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 7010555459613533536270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 918839888039215168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998013082) (lf 102266124582958) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 1098994318964588586) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 140749300826160) (lf 17249050849) (lf 17249050849))) (node (node (lf 57727112241161) (lf 102266124582936) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 900825483422728238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 801728703729385480) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326259) (lf 855775192826740774) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 1153049059096592422) (lf 155655)) (node (lf 57728185999397) (lf 123156845821976) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 1116998268757737518) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241449) (lf 1044923083607834632) (lf 15638241449) (lf 15638241449))) (node (node (lf 109960357789828) (lf 3342703) (lf 109960357789828) (lf 109960357789828)) (node (lf 34637904994343) (lf 8264898036627138740254) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097415308) (lf 7600977394952135344186) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17248936113) (lf 7010402336126691033100) (lf 17248936113) (lf 17248936113))) (node (node (lf 7748434236364146507923) (lf 918826693899681832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 864785697729937448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 950356287525617672) (lf 8120967257) (lf 8120967257)) (node (lf 13872496542763149099064) (lf 7010591488410552565774) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014166282383) (lf 1008911876090232867) (lf 105014166282383) (lf 105014166282383)) (node (lf 1423205656265465914) (lf 123156845821998) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 106994141370981130044981282) (lf 950367285326413872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956119745) (lf 101165807665208) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 828759092486406192) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 927841584031383576) (lf 101716705222821) (lf 101716705222821)) (node (lf 7047028807) (lf 1135023662652096558) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 7010510420318724866056) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 900806791724908574) (lf 3288719401) (lf 3288719401)) (node (lf 6510190665) (lf 8265042170506912530496) (lf 6510190665) (lf 6510190665)) (node (lf 16443662515) (lf 747674507984289804) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 123156845821987) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 1134999473395974184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 1062965519932293132) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 882786895388966932) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 954875282128011340) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 1116994973712973882) (lf 12953575611) (lf 12953575611)) (node (lf 7852597349) (lf 1098994319904112696) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 140750240350270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 855785088431390776) (lf 11074117765)) (node (lf 1400875) (lf 1008911876090232856) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 7527172402059630149686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484331) (lf 1153018270757289992) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080497675) (lf 109962102112280) (lf 2080497675) (lf 2080497675)) (node (lf 12282388627) (lf 7527109338470707314718) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 9150503904843137646664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 1062926485121630220) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080595979) (lf 123158389325870) (lf 2080595979) (lf 2080595979)) (node (lf 16711622839) (lf 9297996775047603634216) (lf 16711622839) (lf 16711622839)) (node (lf 8389402717) (lf 116009618112550) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606910172) (lf 792724804620124198) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8412490009117514285188) (lf 1135030262339436640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702576) (lf 954876382243618894) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 1062977069569114216) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 6789194542823244169252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 1062977062656868412) (lf 10134610055)) (node (lf 130303739125925) (lf 1117005965339246616) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 9150593966940080570422) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648378493627318318) (lf 1098953083654209544) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3288457225) (lf 878307491057238046) (lf 3288457225) (lf 3288457225)) (node (lf 16443187349) (lf 7822338308443889827870) (lf 16443187349) (lf 16443187349)) (node (lf 1777875) (lf 9150539935839179931724) (lf 1777875) (lf 1777875)) (node (lf 2040055) (lf 855771899660582926) (lf 2040055) (lf 2040055))) (node (node (lf 14832377997) (lf 900827140340645946) (lf 14832377997) (lf 14832377997)) (node (lf 94905178124558541550665754) (lf 9150503887250951602216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778271) (lf 1062965521677123622) (lf 778271) (lf 778271)) (node (lf 2105597) (lf 1098971778305130538) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981061849222) (lf 92362064068632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027619828400288) (lf 1008906378532012078) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16577781927) (lf 6789041405042750504968) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 765703200144965670) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 8560090984400371990570) (lf 1138821)) (node (lf 57727649128457) (lf 102258474074136) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1008916274136809518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016073) (lf 140748226887688) (lf 16712016073) (lf 16712016073))) (node (node (lf 109962438189188) (lf 3277173) (lf 109962438189188) (lf 109962438189188)) (node (lf 61027123601455) (lf 819749700785061918) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532717199) (lf 9298077849736501100602) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248886961) (lf 747685508469276684) (lf 17248886961) (lf 17248886961))) (node (node (lf 1243006692703223812) (lf 1135014319756378152) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015777091735) (lf 954857690277511208) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 828737104602660872) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360920) (lf 1071934784022216718) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 855771900802187406) (lf 1135014321366990912) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738356244535) (lf 900819992575541302) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 950360688390766642) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1062950677867495480) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 855780690384879664) (lf 4630585349)) (node (lf 128105521160357) (lf 1135007169977434136) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 7084387493895012302902) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 6494019600652427411464) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766697) (lf 1116979577059917854) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1153014972490792972) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282224791) (lf 136350985904248) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023607) (lf 7527091329569755938856) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 950352989393338382) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 747687708834709540) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 927847087897952320) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693637) (lf 116011630624828) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 1099005863165591656) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 1071957873766400056) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 927851479636181016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 9150485880549023481910) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 7010591485112017682440) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 116559171977240) (lf 5301985295) (lf 5301985295)) (node (lf 16308920467) (lf 9150422816960100646942) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 9150512912042392404040) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 1153025967607234572) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269899) (lf 878304194132918326) (lf 1269899) (lf 1269899)) (node (lf 12953526441) (lf 7822284270745919422504) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 14161281084) (lf 15101305045) (lf 15101305045)) (node (lf 17249034479) (lf 882796797167697958) (lf 17249034479) (lf 17249034479))) (node (node (lf 88858040197222780681601030) (lf 94568603435032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691389089) (lf 1008922876307046484) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 5239505895649074839560) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1153018272636338212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 1099008059235991612) (lf 13356032135)) (node (lf 130304007577741) (lf 1135023662652096536) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 7527136375461634375738) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 9002866866674037407752) (lf 1958123) (lf 1958123))) (node (node (lf 106505) (lf 1008893184392323102) (lf 106505) (lf 106505)) (node (lf 134152768077972) (lf 8265069173412979130398) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728711) (lf 9298276018015710412876) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 738668408241160206) (lf 16577880247) (lf 16577880247))) (node (node (lf 120957017735316) (lf 954870335869190202) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911211163) (lf 9298086847040151207976) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589652184) (lf 950360687853895722) (lf 140752589652184) (lf 140752589652184)) (node (lf 17249018081) (lf 96767761154096) (lf 17249018081) (lf 17249018081))) (node (node (lf 22542605918217) (lf 918826688060915736) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 900822184887795758) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 1152999579059339272) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178801) (lf 792724797909237798) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1044928579018129450) (lf 1138823)) (node (lf 101716168335525) (lf 116553870065688) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 954875276826345518) (lf 13893181639) (lf 13893181639)) (node (lf 9150634525732254580904) (lf 6789140484234552836104) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 927836091842150430) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855776862350) (lf 8265096210403906191418) (lf 130855776862350) (lf 130855776862350)) (node (lf 140753462198448) (lf 87970325954572) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1220741) (lf 102266125443130) (lf 1220741) (lf 1220741)) (node (lf 100617327796375) (lf 819747494782418984) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 140751649439752) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302006923448) (lf 1153052356020912142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15100813471) (lf 954873083104755784) (lf 15100813471) (lf 15100813471)) (node (lf 35738356211743) (lf 1008906383632629814) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 1062965522482430002) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 104464342564924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 1071953475719888944) (lf 2483200005)) (node (lf 128104984289417) (lf 927843783054671896) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 8264979114614571089974) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 7231889363602151653384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 107212987154456) (lf 11610988683) (lf 11610988683)) (node (lf 105564995944616) (lf 7379517371482252951582) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728707) (lf 7822347334334842257472) (lf 1728707) (lf 1728707)) (node (lf 66528306045013) (lf 8560090967907697573900) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330428896601853558792) (lf 138550008840259) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 9150404808059149271080) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 116008006680590) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 828752502127525924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1315106069256880132) (lf 1008919579315667022) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 864796144299327646) (lf 954873083708735560) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778560549) (lf 134154579509308) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 140753864228980) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 1153049060304551992) (lf 4764803079)) (node (lf 837764100167843978) (lf 1135017065582231576) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291179273090748661770) (lf 8265060179407863906358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484269) (lf 8781478916191355863048) (lf 16980484269) (lf 16980484269))) (node (node (lf 86871016292486) (lf 136350381572120) (lf 86871016292486) (lf 86871016292486)) (node (lf 12416606373) (lf 7600923336363444011038) (lf 12416606373) (lf 12416606373)) (node (lf 778329) (lf 9150593976835685220424) (lf 778329) (lf 778329)) (node (lf 16980549845) (lf 9003056020057410568204) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550660251) (lf 954870335600754742) (lf 12550660251) (lf 12550660251)) (node (lf 1116998273120780456) (lf 7527172394363048755240) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832804045) (lf 950352990869733412) (lf 14832804045) (lf 14832804045)) (node (lf 16846282943) (lf 1098969579281874982) (lf 16846282943) (lf 16846282943))) (node (node (lf 100616656707719) (lf 900806791724777496) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115288670369) (lf 1135030262943416416) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 630578718649188360) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 855774093315112996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751668233) (lf 3244397) (lf 140753863868476) (lf 2751668233)) (node (lf 8707655931444491223180) (lf 774711505487986718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 9150449853951027707962) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958095) (lf 1153049057083326472) (lf 1958095) (lf 1958095))) (node (node (lf 1204243) (lf 1116999920575774750) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 9150539910550412492830) (lf 34638441930803) (lf 34638441930803)) (node (lf 1630359) (lf 9298276019115222040654) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 1153012773601722382) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1116999922454822970) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 9298167911833444024360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589619360) (lf 1044951123436044330) (lf 140752589619360) (lf 140752589619360)) (node (lf 17248821441) (lf 1062946279820984368) (lf 17248821441) (lf 17248821441))) (node (node (lf 57727649128487) (lf 1134999473395925016) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 1008908577555300398) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016103) (lf 747685508200841224) (lf 16712016103) (lf 16712016103)) (node (lf 3227955) (lf 828753594928267302) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1153025969620500522) (lf 1204363)) (node (lf 128104984289447) (lf 837769590141796376) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165191) (lf 1008919572671741998) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 6272640657369000624136) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 3506553) (lf 5033517067) (lf 5033517067)) (node (lf 61027123585063) (lf 1135001674701570078) (lf 61027123585063) (lf 61027123585063)) (node (lf 647245) (lf 9298276008120105762874) (lf 647245) (lf 647245)) (node (lf 7852679219) (lf 1098966279404814348) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 112161730093132) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 918826688060964904) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 950357387305697292) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 87970862825492) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 1117002671837872200) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 918836590108311610) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990851) (lf 950367285863284792) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 130852622024764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 1153052358302613552) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 1135009369000722456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 7527136373262611120182) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639378441399517284) (lf 792708305234821128) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13758472325) (lf 107214597963800) (lf 13758472325) (lf 13758472325)) (node (lf 11289920815357227327522) (lf 9150404802561591132190) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327672045637) (lf 9298167925027583557696) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 8560117989505461846028) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330573028832560988168) (lf 107214866432046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710617518104) (lf 7527109343968265453608) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1126020867216195738) (lf 950356288330924052) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 14020088513050138345532) (lf 1062939682751217700) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11342749829) (lf 1117009268907638868) (lf 11342749829) (lf 11342749829)) (node (lf 35738356228145) (lf 927853684967718988) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241445) (lf 140750239719486) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 8560036937906308562980) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 1044942872669356092) (lf 9597689991)) (node (lf 97318390292645) (lf 1117004865827602456) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 9150512902146787754038) (lf 15772278987) (lf 15772278987)) (node (lf 139104127393965) (lf 882780298319200264) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113260302033030) (lf 107212987285534) (lf 113260302033030) (lf 113260302033030)) (node (lf 16443138213) (lf 8265042151815214858270) (lf 16443138213) (lf 16443138213)) (node (lf 679959) (lf 8265069198701746569292) (lf 679959) (lf 679959)) (node (lf 8121147507) (lf 765699907113009166) (lf 8121147507) (lf 8121147507))) (node (node (lf 10805797005) (lf 1135014320695902262) (lf 10805797005) (lf 10805797005)) (node (lf 33539064487979) (lf 9298059825442386935848) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810637) (lf 950357389050527782) (lf 1810637) (lf 1810637)) (node (lf 140754267521214) (lf 93469226270762) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 819747502366670982) (lf 1008893184392282136) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 869299194036617376) (lf 900819985864507438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257863) (lf 720654014831771656) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 1071946878650122276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349415) (lf 7379454321087469649950) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 7822320309438543102010) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248936173) (lf 720654015100207116) (lf 17248936173) (lf 17248936173))) (node (node (lf 3422773267) (lf 107213927809064) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 9298275992726942973982) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 9298276029010826690656) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164280) (lf 1153018271159943182) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 918841539252813888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126002723126591642) (lf 109962706092078) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876647) (lf 140751649718314) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 97867272781874) (lf 17249050817) (lf 17249050817))) (node (node (lf 31339370061861) (lf 109962706092056) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 918839882200645678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835915945) (lf 828750301493657608) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 1044926379994873894) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p36075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29dc09380d102fd46e638d872b0e7a0e0c58251b38eda1b9c35e86c90e3e46a28c2d1850dce23f447f877123661d843ad83d30d4a1a642dd916ca3671e1c5888677094a2c328c5c17b073e2c028c2d18b230946be36086cf234d462e8c591af14ee46cc8af8b06a36f0b141bb51b3a35e29dc8c5838d0ee245cc1f18b0506960e7458151afa3160e348d78b070ee245cc1f18b0506962c0c1cd8b00a35f46bc8d8c76d1f4546be8c5838d0dce23f436691b11629462e8c58a77235e2c1c35686cd0da22c5458785472102215445588a923660ecc58291b58e3a0e0c39e51b3a35e2c1c37388fd1f2e46c61c18b050e56055c1be876321a6063a8d7c771075a0d441f151ad8ac21d1a8d5c3b1234b0b141bd518ba3161b9c47e88ff234a0524582872b0d821b3c3b691a98eb6469e33786730b4546962b1908110a622cc3e1817b024227928d1c8b310a50ea61d4812f03191b2e58786cb162946860bf919f81962c028bac505096245d28ced081078a466e42c919990b6207a8cbc51b0c1e1c5a3c3c5190f0d465639291938aba19543a351918dd604bc16283470641463e084816ea31b0ebc09790848f0f066c3c3518b8da22c3a8c4c5090ad5461e45988170789461658891838aaa42ca8c0c417089145fe850873ca2fb22ac454517b8ace0e4c0a4817a8f0f15543c385729077226c41d5179896213fc2639177a14e42028bac4c7027620e641c88ab0f7545ce39586e70ee20e9c3ae5171907222ac3e251678a32459a8b7c73d0ad6428685088a8a2db1b9c2fb85a30e5219bc3ad516b876245a616283208f93216c3e451678aa61dec2b9516590b2216c44f5163878a45863e188b3102d457e1cc8b00836b00ec0da515d8a26156c267515b8aae100426751598676143c09f5157814a43422f3c5e90bce13ea8aac72b22a71bcc3ae50ad835217a4856459d8b3a164c03181e2a2a3227c8a7c85b0f7d45363f987cca2770bec2eb913aa237178488d514b815a14fa8a4c00d0185451e3738714a28b187c14e809b0499450e2f0821f2211450603384faa16f13a427590b690232214408513f81360a54126513d835a0c540f0513b833e07b414f81d0a27302a412d513787d211bc1ff5135a1e21f32415c851105544ce3ec87cc836f067c0db447b88ea11ec29f513188e614fa321c61d0c8544be20d8026a25b0fa426083fca2470a0c04d9122a25706b42c9859903ce006416a5129835a005c00f81e70b2a0b52893c19f0b6a06ca892c6190c7d448e0cf8248a243144c27d511f806644760cf85ab036d42b603781e48e33013485647118e2213ac38c486d912621b20acc15b02b2009a88dc06903cd1f8e3f3879121911e363c687e28f171e2c005511982b20dea88bc18901ad4456319853ea227224c43b488b91162294435441187de11e4208447787d216cc26083fe88e311dc238853e8fe7228c3f947c1827e1e763ce87c0a22314e424148918d7604443cb8890a21f1fdc44987e68e871d0c297874aa21b0fbc208479580de13ea1c5c8790f2a20441c5510b8e4e1aaa447c885111d442603481e2a19f077c0f080170b26097243ec3c107091e6e3cd887c8fb3228c3ec47dd812e11bc867824e8f231e443ee48678b0e1e6c43351078c3a092a314c6270c5214fa3f7c2ad0fb2228c3f751058b46009c0ee85a3004e1bd40988324a2071f6c3f2c8a50fc9121e10a81a72206071c2c4858b090d440e006800f03c6164c12d51018fe61e363c690ff901a0e1287ec62b04b543ee07d82bc8ff31e543fc50f982a20dea87bd0f1101943d687887a2a1e70fbc02785cb08191ede1f7804f0b96103a3cbc7970f6d43c645187e2a1df1f6c3fac8a50fe943b6052825a890f078c00b825a8903121c2968480a1d742a40b950e98c86439e05a887b0f4f21443d350e58a26438e2ad84d0a1c300c41f7809703460d7c07d824f0fc61e343d187b1016a044423284bd0821437e3d290dd912620a286dc097016943660d3804f0b96071a86bc8770fa3224c3e850d58b6200dc0db48638f22218c2c350d381524346318825aa19f1904866c7e3114621ca865c54f0a2215c2864c1a300b20a540e940df91661f0a06ec0dd002e037a71ac339065e0cec4f44a2186660cf45104e2f80aa17540e94e279c4e387c71782871c69389e8648e2705023882864c29304fe3902863c0af0a7d431635385bb0db5430e72d86fb1cf943061a783e6a17f02ac29f50bd815218ac12e50bb879242e644c889b103542de2b6875b0a72124285ac1f703d6386a859c5190f0615ca858c14b031542be319825aa10f1cbc39685a28897421c0c9815582aa009a222c44b09d21112856c3ef0996171c208462f819642aa316c62f0c5a14fa855c9d1019e276a854c14d029e009a853c855214b22ac41c50a382aa02c2850c8ab10a9427e2308498a13b069c0d48240a137105c24b5099882e124a84bc72b0ebd42562a8856ea127388471e81fb1c894246318825ca11f04fc846c7c311661ee21bcc25704b6054431986350a7d0dde1bc853d06ed422e30e863ea113174430f8668a10f04a40a981928cb706f4306823c8c97192c32d85a2a10b055c0c650838a1e0cd4380451f872e029a26bc4b109ae147c26350818ac613fc2a1856aa0ff052c0c640a7824e05ea051c0a3014e14fa83ec19f0369) (ReplayFast.packedGroup 6 0x462e1d1877722a90c7e4558896863b0c7427c831ea1db2c042a0808f16262c448768b0524622c542a385070ac615ac1d48a770292214c45987c3231548c62a08b01245648be379921ea45715041d58b00a1db150458088fd07460544162837723420dec0b8872f21d9462e4f281212315487e3b59216a40f0c8418f85e50262078a8d0c52f0a620dea8cfc4b10d6a131a584c6d709a115060478b13160e467c53b89e5067604842a08b05072645ec3e188b3102e2c2458a915f87060f12584c9e5011e2c4c287919f14ee0484583833b0a822c148bd87c311661ee409f92072456145c03c8b088a832c1c8cf8a7722be15045838151233e29dc4f28121011e2c4c19d850f0ace468490f522d87624552915d201240d48a609783b520fd481e9038b10a44b042490cc15102dd481e0478b13160e141c2b1919f14ee279419d8121240e2c141c9917b111a0f243e188b30f7203cc09f5207a33e29dc4f28121160e023c589833b0a0e158c2a0815102de042409d87b90f7a22cc44d87c310ae15ac291916ea40b12b4584519f960204bc8cf907ea3a705ec8d5d1610791467e1da8b008a832c1c580808f162614bc29885410aaa156c2b08b11161e2c5484086b510aa22ac45491b523562c128b7d19f02f12c2e85288969607158c283854722dd2c065808b1523a6023c5898b030dc648ac53b8567024e48140cd8b1113ca141c2a38335161615ac42c885710b6226c44f87bd0e0204fc35686b500f22c3c58490e5896a4392902cb03245629dc09391d3240e2c442aa89e5161605bc29b8777240a3e8c9148fb696172c0c0478b13066a143c3718109161604ec8a89082a40f48ac53b856716022c540478b1316061b8c28385470ad6214c42c88b310b61f0c44f9225240e159c581814302a24862915d1d3032a48ac58891e58aaa47943bb84ed0ae548ae0a591d3032a2c0458a808f16262c0c37185630a0e151c2b5885910b6227c912920782de2c2c9035225811e2c4c283856316022c542a3856b10b2216c44f8b030dc6156c58786b5240f420c4f2480b9156202a902c55516022c540478b130d5a1ad45858b0f0a2213428ffc03d01851ffe45987fea3e3225c3804b0b96022c540478b130d6a046c5874b01a3a6023c5898b030dc61584585819b032a2c4453b89e50a0e049c19a876b0e3e1d14356908316021efe2b18895113e22cc42d87c30f7e05fc074813e9617474c0478b1316061b8c8f88b1123fe1e0491284fd0a2e35546a88a771612279409383351f2a2c2c582839d0292029c3e187c71166226c44a87b910861c14902813ea3e3474c2b08b03011e2c4c3b5871f1f461d143a391f114ee48a40b7810913ca0cd48f09207160948a647e8151029e053458282571ed20d7c7c286a705a92c2e2b081511616489e173816ea44b2c0c0478b1323a647fc4f283350a2e2c24276856111fa052c8fa90b102e205bc58280a1011a095c03c8e3b1cb639a41af82d91c95486e0a8921a908322cc42084e4a41f1bb437885a2a40f0e9c9038681212d47c60ca91e5075a13e43ae51d39606023c5898b07065e483c1ab877323e1461e1cb918723a5488e15c8302a41f2c0c0478b13160e0cbc3718b110ac6141c4f283570246483c58a85470ad6216442b885b1136227c3de908302761ab435a8109161e12d42ad84d521b20bca907c7671606023c1ab8b13241e2c1a871c4b521c5488628b856ea30f1f0c1c191869043208c410521f8f72463c09d4b0d90b20e0c586521d85520f2290dc56102dd4866582839d014d485e38f875ca42b01e409f52138dae15643a2521180f2396a907c32f23e347c45834b0187422c02906c6772417105c904c4590921481e1d383e4a40b10a427250d3a1a60df28ffc78123fd480e1d99084a4031da48ffc5530ae50ea60a583a8a3fb12e429f51a191661f0c8d051fb8dd61c4a8fcc079027147de27c91f5874a42128dec817103e22cc42d87c310b246f40bd51f3a312048442e817b0f97208c3e551f196020adc154902c9003226c40051ef90ae479e44d87bca3c71ba437285a2a33315548eb4115822a009a8b1d16302f52c368cc83c496171c943a2488d902e207c459885b0f8621640bd85230ad51b2e449888c811f1b2c373808f160e1dc48f18b0b23ce1c4c27485190a362c4458484a1161a47b622c91eb8cee12428f0c123073a47828f1c08f160e1dc436587871622479c8f18710a3d306548f251e7811e0d4458351e5875a41fa8f1c4a70c1e2c228d1d1a30f85478628485630292471c0bd51df8e521c9c2d1510b8972442a8eec29d206d476e39583b30ec5476625a855709a1475e25a84d0899b100426651d59ef23d6c14b8f46a3a7049c8bd51d1903e1f240be51cf9f120f047b851cd896a13328e5c5610e89472642d8858a38f423409d51c5824245ea047c76d011d47060a58192811f0ee415b86e723761b2c8e0870f0c1e023a8e1c41b09f5470628d808f93ca2c2403c8e47011b0234006808ea2db180c8b651bf865a0f228dec4db0ad546ee1548b008d9727943658b1123731dbc47fc5190aaa15ba365c8ff0a86151c36548ff8a12158c2b5885310aa22cc45587c3115223fa8c2c6c10d9e168a47fc563230a2c1c37386ad11fa23fc3b691b3162a46e43ae875b071a19dc5808b0d236a2c141d883b31606)) (q (ReplayFast.packedGroup 6 0x4a1e85288550ad54a160e4823ea507046c36d52818252009a883c51b0c2a441c22342c7858e041a93fc5c7081949f61da818ca3e3141435a854b098e45d485284e323e149ee2aa8570a4f31b8c28284b10d6a152c8418895112e21048528425098549de2d5907ca4eb04a408352738bca079a8dec4d521e60bca1b1c363106545e638f875ea2db10a44204839907204e23c5c78b0f6144fe35a9082a26f1c7c3ad46c38d861d6a892c2c50639441e27a8714a1f7013420650d58b7a1022867c417088142d601f8043099d38be098806580ca13ea510c54f0add22ce35688ab8c721cea452c12b004d1506198854090b31db442c47dd8b5e1f72446c5631119228e2b191bc86f306ac1bc489b8eda45b244cc54322f106d62db81b4912706ac86748898b4a4492443c1a1227d22162d7913690ff0ce4510487583ea42d2438c1a521f521960fe8e2e90c3068c883485f833e43520bec56702f9073e0d081ce8583069416042bf834a0afa161c1a505850af60d282bc83a706840e941d183420742126c1a3049909260d18248849f068c127424b8346092a1fdc3e907f50ff61f483fc87ff0fa41ff44c9896213220d9c19f0365131e25884c6898712c426141818ace06020bcc56702f105fe2b3817e891b159424641b1833e06c23c7c8930f1d1ece44987b2900b224c4024847914a211a413c8a5104d1f3e45287ce90a3229443a47ad91121eb23f0c8890fc120be44d882e909f226c44c4831915620c2419c8b3106520264598808902b2054443484d902a21c2416c8151059115e42884568f3321443cc47a190a21e82403c885100d1ed644287b48b0f228c2c34415914610523c5c8a30f15212e451887e8b0f217c2c3484990ca161a423c8610b0d14a64278528908b21342944843909614a2419c8470a5120c6424852889cb2114272482f9086139222bc83308ad105641784148f3320c420a400b8f32002a3c9c79300151e3e3c7800aa4e317540eac1a103a949be093817b8ace05ea266c5130aae1332841c6e32105147e2b3851ea2bb12d48ae4477807211da88dc1a9223545160d19144a27306ac89c5109835244228abc1ab22ad42f60d590bca15f06ac857509183564242204c3ef0811103e1f7840e8d5712e435541078976041a0e3c1a7038d07960d481e483cf06a40f342578356095a0f1c1a903c507860d481e083bf06a40ef44d5896a1352267c4b5099d134e25a84d288c70fcc231440b87de102a206c3ef081909760d5825c84b306ac12c425b8356096a16ac1ad05a948d61d79234875306541d44b058e3e2c12917c3ab245d442e376910aa28706a48a1448784be121a936c517212949ae2aa92698ee64882933c7830add499628d860f0e29498e39487270ce645b48c28710a4c31db438b525f82960ed4097819289a31454268525d82920e3492544d18ab612d408d86d109a1496e28487c121012c1e22c84828f831f0442e47658c1e1c3a366c5610d9a1c7c3b287448ef31de42b086cd160e1d1436a8720a4b300f404246d382460c1a361c6d30d86469a92bc71f0ac2495636a874b0e8d494e36291a69613156c25a811b16111d2e323920e8dab193c36a874aa4a3202c3e2523d886e13ea8c4c4c11b15444e3208829a22620a242dc1cb2009216638987170d8245b23dec5632312216442b885b1136227c3de850f067a01f42f7923c8ad7158c2b5524f86661b8c380524d8e3a2c0a925c567024205ea924c10923ad1c8639187210b45491e8f78136a48b1ef444d881b0789458e2a99162a47b48f409f47f791261fda921c6f3076d4906199923f8dc61c128a9c3b522a5131625884c4a3a7159c8e9523d89c61c1291dc76524731b9c389523190020c1a8f9c56723e548ae1bb815b21a306ac8685207824204ea8e8c077027d46ee2588109098d45be25284ab175e48345d640a78ace0e84053483d882e47aa411c85b10791ebe41187aea1fb00fc0424141835643f209bc14109b604da8b1c77d2441456e387910b22d9424e3ff88169f97479c40d4e41894a2f1a589c4db09b20c1a266c4b509992c4625a915a961713b427c8712960f1ba42fb870e960b1d94580c6e70eb929de3798b1123b527967208ff103de3f2a454cff30422424a3e1c1cb060d1506091830503fa04fa18fc56722c5047618f88a8811f04742a0819b023a15040478b13160e2c04582819714ee27941c98121067645ec58587c2a2c30e4c09083c522c245ea8aac5670552032c8e883c6a1a745f440c4b0196022c561d8922a96231cac1d8815721a648d2587c50f24612c2e459881723760f2247ecb0b0e0104765888b0f011e2c4c28385630a822c041d5922f162a151c2b5885311661f0c08e8b05032a29dc4f28121029245ba08ecb0f16020eac379854111fa455439583db0ec60b149034115823a045291ac12f240b055c0c950ed88b214fa587c08f16262c4458390ed246a2c1491c8b1507061c7458186ad0d6a2c3c25a855b023613442899204a4732c04379871f0ece1d7291bc2f306160bc291acb0121da48ae3958151234943b60478b1316222c1c2b18b01071a0ed41d88a77160a05248768b150a8e0e0c8de83c506762792876c71f0ac22794090917b0f8622cc42990810ece2c3c36b87448a8343b42a08b01245648ce3bb834307c548c609d91510e01) (q (ReplayFast.packedGroup 6 0x1e042a985190d79002e416800aa64b02a401345878b0e2092789c33523e1042e5d5819b17563c4c08551d1867a4742990c6ad109e420a98fc0a504b5495e3ff87b8a4a7018c92c521f895612b45d94f13a66e15843b5871f0e8e1704789892d12521d2c8d4d2530eb53c4e3b58f12a2eb1d2c8d44f138e3e464c789875b0956247c49092569e2719dc2558f07894a2efa720c04322192f3699b85610ed61c7c3a385c102a20e9c84b837d243e18940d584f1241e280e1f9853e9257172436d491b869e090a085c91b17560654989810b07561bcc49589cf0eea48b43b089fd0cee280c5e689f892571bcc5d583ab032a24ac54d8775245a1d845d2867717922e1c5e6c0dd019a0e7c78a492b8de60eac49587751c8124ae37983ab12561dd43b08b938cee12945e6492b8de60eac3ba87610cee24ac35a8349011e01dc19e932486930d2415a83e0925712945e5410b832a042c5028a07139e11564fd812721024d44429410b832a042c54d8a99153e4c849ae931e82174c4c2b38121021611545e78bd7172e2ee45ea891d8962152c19a86e300f21ad409f87b90f76453c42090a5113e130c3dfc4230e0511560859313123a11543df8927895a2ef23dfc12126aa12b45dd87bf171d11563ba83a726b2425a085c1210ace065498984211726249c4958bcf17ae2e5c5ea84b10a960cd437186b522ea04340858f07174a052438e92df0f8a1f1c8528831109e479c41784c3089a1c0c09f8057107a16a42e98077179217cc22a884d00153c1e3ba8151074e1cac84b837b0cee03745c3932b07423c1c16d8f1297272e4c5e98b950a8e4d7c5d1933d0ad52e4e9af8b93174312ac2528bc5241a2f325c9c775024212949b0808f056a184c34c867717422f2c5c987bf873a0cd43df913ea6c301dc92d833d06622e629afc77502a20e9c39590970eba0df433784eb09ea1bb40d5825b002e003c01191a70c0a4d841f082b526bd4d861a7935f810a11229aed13f22ca42029adc785232d246e5d5891b06960eac9ab86e70ee21d74393876126b64d6625684a526b14d6e4968929234e226c3678710a6b319dc5da53578dce1dc41a5919692372eac0ca923b12362a6c9a9c4ad1525246e48d8bcf123b12b45db491b92362e5c2568b8e92372eac8b983510962159c9aa814925be1f1448d892d12522f5c5dc88590a961c7425184e910622f2422691ea923712b425584a5123a246c5d98bb510b211649a95355973a12b45d253538cee13a42484e419c8219dc3b0523b8ee21b2637386c8a347468c84046c986a2465a35ec71f0dce2c143ad83cf24761c5c3a386c90d7a176c999535181be4d0c4fc460b8c161c429a7c6b525394d360658b7ca697037c96f53498e2e1d743b086cf268f176c8ef534589f2064a2ddc34b0eba1d8499887170e521c9c2ed85bb0b454d0e1d09341819605fa99fd1df0eb54cf61ce814910a6037c937533b8a7e0df499cc635015e096a8b4c4ed09d60e8c8b4460d873e05f2300c6010c1a168a99bc76b0e3e472a99ac5c1266718942d153318ee248e2993c00f264d4cbe162932d8e560dea995c0cb170d4ca68a7813ea64f157c05c90eaa64b420442b884f0e02138c92d53238c2a1c5a990c19515394c7e0ca8a8ea63b03340bc531b8abe14fa98cc85723ce214c3ff8123027604fc084807305de090c15c81c906094c5e1d591df0eb94c560e3800d03c54c4e9898a050a122f3a989c50509fe281a988c1b7261f20b43eb467b8c221c4233cc67b0cf2168a986c5c308194c2e02f80daa613171c20453078ede48e2982c7cb11414c0e8e4856aa6031cac3b152ffa5aa05ca97ec4f508914bee20b8490a5f319dc3ad474b8c9e1d2a97bc44f10651b9637286aaa5eb012420552f38a76120a978c5c7081d4a1e94384c6a5df103c2e18482a5db01a40f352eb8bde4902974d0a902dd21663738858a5cf1b9c3ad52e58c16168a971c5cb22194b8617590c505e54b7e1ce814924dd4b76031823ca5b713d424c52d98ed21d1296bc8fd098d4b56024840ca5a7028406152d18aaa05c2967c4f9031945be308916ea59b0d4c930516f86a645ba965c5552593145c2b8527d825e49f241cc839098d451e28d8615228d4b1e4088792a58b04bc37983b506414b0e29c8484a583076437a85eaa57f010c04352bd8de60ed43b152bb80be021a95cc3b325694ade36883530e254ad6395875ca567033c77f51c380ce470a8ddc6ad23754ac62718700a55f010c01e8480a55b1df4510855322c619548c986d50a72120c23e8049081d4aae37782c90d554aa605180c29443144451052a38b462ec622f867109212ebe1bd83770e5e44e25d6c6190b4a17cc428c64110a221aa5d5d2a317562ebc2548bac975f4a8c5d58bb1254e13a425191ed175d4a9e3b99094a54b0dd429f52a3a4d62ec28a8d29122a248fa950c03f010d0b1e2ca86da825704ac163529381724a4a94fc0a921a14a76948915121054a6e907875aa53300f40618017010d49263569248a52f18b42478462a47f0cd491f5295825e0ed437983249613144c58452618dce49828b7c76d0e212ec65d884ad22de2eaa949c45d08fd4a460918335027d4a3e423886aa51b116c29f48a582622292933c51924cd1dee28c877b0add4a2e06f88530ad5429e2a186b52102429c2615289898a) (ReplayFast.packedGroup 6 0x52c60a883a7265952be49689ad0abe03042424ff38452071a7dfc53d02dd388606b849890eb38847f988751f7e080471454ad86de14faa55c25904e952a62b083f3096e0544392853ea94f529c24e84a71329529e4d284a1132115761f783f30ab9529638f83f3096e15840a5853ea9470fcc1f891ea9fe738847228fcd03de3fca99ec3ef07e24cf2a50c22b28f1527e2ad84cea93b06e41578244a93709b43a1549986764f32a4bd08706f552560dc82eca9271db497354918a9e133a9a4c4cb081d4b962ff92e4a60f14643b786e726924c1aa47c0cd01962e0a208c0490b861042a46ccb10952329aa45cb53169e1ad45aa53158bc208542df9314a9130b741bd5487819e2bcaa42c1ad03560dfa9bdc0a526f5520e35585a2a90318dc2d1486583422192a3fc0fb0056224634f8890a29b4534161547d911a0f229f6c04727d951ee2c581c6a8f316fca3bc047038d51d62f081e0a8e71a7c16154718bc20c340f0546f8292492aa36c5bf046201040e35465844a5192a35c80f0fee0afaa34c5e103c9519e0b182728afb15f41605135a26a06daa32c5e100c60792a31c61d049951860318084a8bf1f5c3cd863ea8bb422ca2dd0cd228943de1af824f21ee0e22a2cc5e503c1515e16b837aa8ab01a40ef5453819a3002a28c6190c81513e2459088a89b0bac1328172a88b1784a22544b80c6078aa24c06303bd511e03185e103c50d8e899943086c30d841b1544583c600742d1544380aa50aaa20c21d287f018ca1ec5e503c50a6614c809b049950ee02a81d4a87310c42f95437869e0232a1ac61f04994ed62d585d1276a06caa19c5d10be550c602c82a1285550be0318026a85b1e440e9542b8bae074aa14c0cd17e5509e0549090a84b0b8c0b9542385d205caa10c0cd1661507e42687dea83b17948844301806606c217fc30109c60bfaa0dc203041238f2a0cc2ed09960baaa0bc02d20f944e63158263227150562d8940f2827435c32054118ba216ac9da940f806641f2a06c675083a1242a05c0d32145502621e85bd0086103aa03c5b90b821c3aa02c06927a5500e2af80c102e5096612c825d014a09f2a00c0430b7a10f420653ff8e3e1dac9094fb99f723f547df81f91c353ee67dc81ed040a38a27dcce5303de3fe2710ce21040607dc1078e109c433ee410481f11c413ee67dc8e14a7fb381c7a881ef1e794fee01f808aa7f30bcc08182d4a7ef07c40d953f38526092a9f5c1f103ee3f228d6d1ad0ed61c7c90993eb27e61dac38f86810ebd4fd608583e2a35b1dac38f91aca7e70ee408583e4a7e3035c24953ef8036007490753ed8b8a071a9f5c76b0e3e15849cd5029869e0abc1f0502386be407a804d02320520d9480453e9834e06ac7e253e78c6209627dcc1fd1f714f961d08bf8a5db179497653e38a9e14442b94baf82ae2eba9f0c4410472110a361c1950d854f7e283856a832306443a353dd8ebe1d8437891dea7b313dc094812d27b2124a9edc0d527b3034c01353d790de17ca947d28f0be54f560d481a7047d4f4e0f386f10bca1d8a8e6c55b23991e2e015924b02fe149c0a3814500a620bc08883eb0f154dce3a381910e89492642791e724912c4628984cd16221ab40849372834b06840d28304a7a3144c8c053cf8ab648629e6c50f02754f2e0a88170a493143c841924902754dce3719372975f2ebc0c753c98a5e14c41be53c78bce079a9e2c461004d4f0e2898b10a783144c22453bf820e009a9dec775075a0f929d0c0450092133a361c14b02e1064638f874b0d8505569d08191031e04b40aa4175a41e1d820b6c55b20fe4e840a584ed025a063c0b684cf01420124013416b82d614c40ba48498e3a1cf2292c0a101b5114633b869880af149422784511082212402b8798a77714242b553b98e560e9c3ba875ca76f41f49dac5f3276721343eb53b18296157c0b753af9ed63dbc1af8f5aa75b1f1496f53ab8a7211f29d4c157031d4e9e27684f7088d468e8d1926ea50b17b494252878a864a1a9d1c19527454e9698783faa4eb0724183415382a649d29d1c561273d4e86094907ea73f052c0b7539d8f4221ba9cdc6570e8d4e6629c875ea6fb048c9be5281825a4a029cbc5030a162942967c5310a5e0eb49679395875a1d7247ec6b511f94e4e2a88574a723145c2bb48fd91fa130a9c7c7c91005471e09391c724dd4e363719374a7171ca43b153898fa21e9241fc273217a09f2381c507271110962588425106e20fc85288410f3a225c09e84290e051efe32b827489af04848e3924a8993013488644258962135c2648425027a1ee43ce884111421efa212c425085e210444a8702a713140c2878a6a8bbf152426345dd8bbe177427d538789fe14142808a5294db29b42848cf8a70b068c0da5383824604ea9c0c3f709894dfe287884f23ce1c14271813aa15f0dec8578376a6fb048455f537b84d205029bcc2af04f94dde12985a2a6eb140c96bc6b50a964b5a9b9c123161d4dc628b8572a6df39fc6ef80ed1dc14db61cb8127111a0f12202c15126590466202811922b94dae3cd8640a6d303749b3c3a101963c529b2c33d00ee04da2aec55d26c7195423e536187460d229afd1e726b3215c84053518d6a1c0299ec51b0c1e1102931c6e70eba498c3b0532b8bc2079a8fdd08d25bd20b61a591fa8d7b)))) (q (q (ReplayFast.packedGroup 6 0x1b8c427880121060c0c35682b905dd54461ce8335024e1b8c15a834f25be1f1c42791e7100249d4a8844518cee11428fdd1fb16ed556e3e391e723a140a609385670dc611942a6902911aa234c51d839d02921c743ba8a070566286406581810f8a1f1c8be951b109e2004535855b2ab646f435686d90d8e1cec8d386390d2617b437f86fd0666142c4f9861314a5556e194834f060e072c4f95029aaba0cd428781270dc61dd45d29029071a2fdcaad92b7070a1f1c407884f23ce20043fb9083240e0c0c35780fb058540a6159877520522d0c5fb82a7074240eaaaec71d02920e7419a850f024e159c37184652aba4b7c3e287c72a36213c8f38801247e420c09f8303060e17b43568073057207f49fb82f116e2070c0e2855b21ca103426a555d8e3a05241ce81270ace11945c380cb03021f143e3951b109e479c5e7908323a2156c356808f069e46f28fdd1fb23a1556e828944d879e3e8a0c8c5610efe064499b48338e3e1d1a294c4ab08ca14a455e944d13be0eac419551d8d5a1ad4a8e8af490670d0c41955598ab614fa419c83329860cf45434529895614a451583432a860acc5035557882e4482aaac3ab22eb1dd41f24529895614a48ba8465289a554e1a1883306860cf4aa9517589523132294c4ab0a5245d41a18465289a54f64198343067a54f2aa8c7ad01e954f61d5922f29862dda8bacc690ac21dfc4ac895b20b3495424f8c5c8a5312ac232953d0a521ab435a90e518c60d0ca2688328a534164294834310670eac3ba86f32a86414c3b0905105664f9c80a835d174914a62a681210a1e159c61b81490e3a1dd4aa88529069e2cd48e887b90f3a20cc45084dd0e0114a661b81490242159c6d485290f961e748e89174aaa31134227883d18b94166090850f08ca513482c834f166a47443ce88a10e024ee636e93b8a0b325644ad87752a520e9ca97954f20b21a1427584f5297e171c220553d89560ca419e953d0d5a1ad4872955318c554f619e832909565544a9e95538756550ca6182b3011d54f619e83290a9a159c4ad8959166a30dc8ba82b502921c743e2917d2a361cec631863921ca457420186c72a79554619e832909561194a268b35056a54a28bad1751669548e2ad9522a7af1e649eb529b8ab61352228c83d08a214e422f86052535553e1d39096aa9b2004911554b80e6111296ed2dd048955261cf946ea5f31dd497c55478eea48b20c8c71f03215516159954387565302aa0c61303720baca9fc315047954f63ba91a70d2d54ee32485a2aa734fdc0dc92dda5ba021aa9bc775074e1cac84b91d70a7e19bc33b84628257053409555358a5e1dd41d3875f07ca4f241599156aa671dd4a98c3a707c551361a183a3289a0d0c1d19530a89b054416291a1289a0ddaa98c151058a46841bb82eb02e6029402380c2aa5f0e9c95a52558cee1c7c92a875aa2eb0ad4a619529071a51bca9746c58ac24cdc38f86d50d8a45d43a3552f9566287c5ed952d82424d02a95c2b32a531dd41d383e0aa4f011c0dc80c2aa4b052c83f818f01425112a91c5132491548627592b4aa3f018c044551ba2fa42942a685030d6a130ca8d8706aa3b156c8de51d78e56431c1be51bda37a475aa8dc4670e7546f628991bcaa3319e4980551780c6079aa8ad0f309a9544e0d382eaaa23143c09f870500e617b4121550f819605f2a86d321266d542e0e082f2aa13481ca83d1ef27754ba6a7492e8aa0b047437f54e7a5ea539c205550382920e0c8aa550187064582a7fd0d3078d53f6006800f01ad53ee28b9180a9f3032c1cc91ab02fd53de1e49093060553ce1cb812106764a7484188951142037c41094f2a9eb048419d88030ffe453c3e4881722b253ce0bf80e7079104f60dc81230dc6213c400813d21060c0c08486ad05720bc2a78c1490726474aa77c393024251bc8469158899f155428884cea9db143c19d8704a42f1da490b54eb8bf6181c8ef54e9817a539e08b816aa9cb053c05b8170a9c70d14a70c1b90475537e1f884b709f553760d681a90645536e224844329b316f488654d780be535601e8088a9a705340d682d50b3e42a2383c4b10a9220c237fc6ff09b21c1aa68c2f305d61a9c16a54cf91c2238c01354cd8ab60544a65c11b02dd532658a8a2ea98f15341fb88fca93b1554288811b23ad4e062a49380a88b04b40808026827b048c371850f109e479c400923f027a0c1c2f68073039206e411f541b835251129dac2032769474628791d0a53b143c94e51518a1e454294bc52d252d45561cc9154a7ef0d3ca4e5343840e506a997c5ab27ed29b63818a6ca56f049c9a150a789fe429a948c3b1265d48fe287923e88af143c94844158a2a4ada1f6c3ed08ad0fae1f584148f330fac3cc53498b8e4d22a62c21d24a5502e230940aa92315849e553978a1e4e5a949c0a904ad45a61a19168836b157c949419f833e06d2442c035110947962889490833306648f2477b8aa61dea8b3c2cd22151af635e9166a78b125c24a841f2789530e15a94c18eea0f82a5fc6f10dda477c8d3875ea24312d489044df81be159c38e917b0292137c41954bd896a156ca5dc53f252f02ac94b516b8de645aaa5cc2f305d61a9c36d54b787de52d62ad84cf8236133a49dc391071e24ea8e7d1cf07760ef47b647858f0a0f9aa59c56102e1) (ReplayFast.packedGroup 6 0x486cac78a72a437137451d871b2a06291a3a2c4dd140d1b1619d884f23ce200491f90832932456418183070d3e03ecac044dd8d8a563cac186c50ac2137419d871b02ee11943a281510e4a067490d9491022e4aa429495271a9918ee2b087670e8e1d2c31d4745974a1c7c5cb93050d5a1d9c3a255838d8a560cac7c5612b11560e36286f3125224b431d5581858643bc432463d823618f2abfcb1519391b8629795808d8b137419d81210e3605dc36286e1033a53348e5954d17ce3094aafc6b529e5553619d9541824256328e5d58d18553e4617985c129713e3e35a873c8dc31374362958f0676048438d81770dee0edc7c8819d1f120d5c15891a906760484a80917b18d204f43e346c5962a137419d81210e3655fc3628f8f0dc246a6ac68bf69f1f05dc0ce8465068a3e547c48f91037253a4158954105e64b7493f86891f1611a47c74f9197ae211ea808ba48dc30484a8094f118560a945bb46c58242042408d93cd0f72037ca378c9d23e2325a26ec71b0d8a137419a86e118811b1638d84dd066a310458a871b197e137438d8c750e3a153419e8b5106521194abf8bab037251bc3e2880b22fa546c65d855b023646f417586ad05721cec1b58639048e0ac413a44dd908e1374090871b02ee301458a8c41033a486c95b81090d89262e3788762908f143cac1871b18ea052409086f7108e310437192df260a471c3e386ad02122004aae830306ae0ae4178898783722eaa423c71b09ba1b864c689890de618ea36ac53b02e518ee38f85610ece1b548d491ca89bb1c6c65f84dd188218ec63a8177180a1b8465d86b52abe420a370c19d299918f636c90e28c770e7437181210e36119496f93050f8e553431d44dd962a137231dc6ad0d6a32ec08d956105e1137638d8cbf0e3631d4090850f2afe51bc3e287c72a36213c8f38cbb0ab6046c26e834523a22d4226ed51b197645f438e81490a9a26344c589871312159c0bb8465237a1ab436386d90e021cec26e86e10dbe18ec31e8831108e113c44091a70cca06747c85591872e1ee48f380df0ffe206c0bf830705120f22ac7c399072e2f9aac6c2a929f1562e1548f6cab131c7c3b3939aab0f4244ab29585829e14faac1c71b2afd560629e8172aaff55fc1cc839317ed55fe63a839f1809558e4529562aafb0ceca80557b83ce10742f28498a23708ec88d8244aaf30284abb551b8ace052438e951aaaef017c06b52e3809e4b8aabac3f7147155ce03c8e0eaae301dcab7c08d1c1d4fe69fc82eca5ff028406b48358ab61354872883525fd55b696e8081048955ae0ef81e100da179a8ccc511233249fc8f25569823605aaab3c1610a7d5596057825caac7106c8905553834e06ac139554f8ed61d1a982d083260a4b7aa9ec4eb09da0c8aa90c777074e54842b955318eee54c21b5c1490e3a0daaa9bc3a707bd549e16c837eaa3b140c8cf537983724de2a8ac15128ef1cac1be533b8e564cea9d6c7270a7d4da6315825ca63b15542ba525580be021238dc62f0e3541660d382f08b33162c2cc86daa053172413594768b1b549ca5c92e105d608f42c6831505a93c6611e9517048936fe13085289b5b171c024910c9b53066c3bb93e291e7048498e48ef8ab60b94a8a48378de61d8241ac5c10b86135238dc3b902ee015a317c19b0bbf15543c48574857717b4039807727ee2a1202bc4ab00ad06463ba845080af0aec02b862f0e3629cc3bf856103221c943a38657140d0646093810914760e740a485610efe234c46a8191266e49543818a6b0d5a299450c85df01a220dc06f81808e37015c15d862f066a1c6c3ba8bcd074e101416c8c2b0742414a38dc2bb00ae18bc0848335024e1b8c9e68b0f0f721ab406f933725be3272362d08d279918be362862f0ace28ec0a4871d023629aca8d93ac8d8b049c3718109066a4dd408d93cd0f72037c95b8c24857712ac15d4529814a030a270c83b10851236128837c8577159c15d8a2b0eea551c1d586f3245e28ec3b0875d14e6052450c86630cee1c6c2a6839f14ca36fc22780d110621f1441a818109c2123215dc05708ca0aec0a887752a8e553ca97867709e22f9c06e95370196059477642bb85761dd4294895b12b231a42b090588a530d0ca9e42bb8236554c61b871d0292159c5f38c63073e546c3e2946e80af12ac294902913be015c15d8afd0efe158439287470cae2a6a15dc9df00ae054419a84650eea0e9caa7952f080a19dc2788aad15de0374a9b80cf0ab63c2457a82db0d6a3c6202bc8f511e2015c3628afc80af2b349b38057069e2a1c5568123066a1b8c0e583071006453c8e84057866a1b8c2a6850f26ce1dd438e812311e623bc23290511b525574a8e8dad115a420c39d8895113e18f43ff8841229e0c0c18385d905760d8409f807900ad4d9e1cd8aaca05314a4255902926ce18be3ba83a70c5e553a9b3d3670eea2f341d393692a9d4d9e19a815108ca1dd41d3954f2a5e101433b84f101ba54dc2ad9367184a307c35a80cd1e320b6c78455618ab654568729514aabf2254a88c0df256d18be33b8a1901ba0e843178f14a6d319dc9b48c2aa05340a4a8888d511a61b145395511aa2232744b989710d8b1dfc3625511aa220e7419a850f024e1b8c96f87c7109e479c400923f210604fc18386ad03fa4cdc5bb555d866a)) (q (ReplayFast.packedGroup 6 0x2fea357c05b21de12f402d86af13ee287415280cb23551abe1c9805b024251bca7794f10f8e213c255916b0d5e2da28b5c20f00fa0a9437f86ad2bbd43be51f8b470242156c0b781432b92474c1528bfa923b152c3c5c6b523691abeae5808e863f0c7c28395d110ba208442b884f10a61ffc06f86e3065e0e5c09387c92bba147c1838705079205fc357814500b217540fb8289058643bc0e9431fa9fe45aa0d2c4ab1865016e3c5831f123a06948d48a2b00b6533453551a982420ceca6684dd23521b8c90d810923e24f34ac88c24a4371374a6692190abe557c67251a9a99a318c62b91f10abe48920d2c1a50a0e574442a90a50a8e24743c594cd235228a4a8e81092432157c25595c0a353141cae8885d1042214c3ff80df00b655c20d2c91d0f16141cae8885710a6037c3ff91a90a0e04848f3833b027e481c2b386e3072e4d740d251a98676141cae8885723ce481c08492190abe0484ac684ab17c124763c5831f123a46a490d491da9c624748b58a1e923b141cae8885301be016c28f891d0286532e2ad94caa9c7141c09095d110ae0ceca80958d127a2f6a49fc39917b524f609086e3072e1b123c5c78b162a543c28781210676574442b91e7027e01cc90381092a0204ac0b595f529d202dcac6893f127a009c8e88b190562075ca7155f5ab1a2df2af8c39916f9543e58a91a986765404090831f2351101e36c840709a91e2e58a82f5063e1bdc3c585070a8e574442a885d214a20848b595f1097a5474084812b141e0e64154950f07920f1c2af8329067227ac0b589fd016e0ac42c6c58d239d57ce2978fbea2d7141cae8885d104221548be88531012037c2a3814907260e0c8b555f19472156c08d8a0f2a1f214c06f839902de050ca87478b9476540c50c41a5834a1e2a926c3832499572e060816aab8f04249bf55c180b62892ab8ca290dc60cbc1cb8127060e05fc1e48289142d45ae38e91b509be45ec1b4817d078e0d9c39f86af0c36049404d82832b960b0202dc6b50a96140c25885670dc60cbc1cb81272a4e23f49ba889507d200e406f87ff1082147c0bf81a500b50c7eae6831e9aa70374776491d945253fc51c4463868a45aa18fd5c70ee64e449f18d530aaa42dc2b984eb063e118caf893970ace570409095011866322448e8c7a88c71cac0a8875b02e214fc33780a38146118a18fcb15063e0cec51a950314250c7e7ca831f068a5404ab88b3eabe30cbc19d8a24ab831554512831f0dc653340a88a5b02de52760849374863f28d40a483930706570418f881b109e4ac435686b5293a296aaf7c06901ad57b628395d0abd7152ca8e55e985560f2aaf3c20307955796277853eabc710049e181b5100557862a591b4abb70cec8b054ff865e461a39ec3830e3a53fc39e5563a3365742401c1192ac604523e4c6e3024e0c0c40191c90f92576aaefcc13183a133461355ddaa4e225444f80df2392576e28f85230ad5576660e8b8b2baf0544aeac55f018205c2ae9c6590182120aae8c5470ad5573e1cc839717d557363b99392a563136c95855cba21e0932ae4c39917f5571e2b484dcab8b04840bc55c3865e0cec51755c18726457aadfc33905560f22adec67f260156ee283832f26d956e633b95a6ab6f0fdcad9557f985655fcadac0cb055246aaad9c5030a92130a31dc71f0c75307e24f8c1eab63127c6485599ab3214faad7c677183d34d66c180eb1a6956b67598e4701c23bfa294c2650a5156ae15482ab164556a624f8cb8ab4f1bcc1d89300ab4b170c20455a38ac21c6aad0d15706f9567e1db875c8e3705440b944dd8e36409c26e51ab82920e4c8d5817cab37566c0be559d945e049cac68a1cab37032c50e50bba1761c02accc72b23ae53e61be94f58c6a118a813d26b0a4e12a465b9026a9e70aa4197812729f146661629494a04f127c5274cb78aaa42da5f9c1512331149e2aa92690a4d1d16278875a8a4f1d1458a8bf306b20cec090958d196e53cc2548526996f12a45ef4799a04e0984809452786760484ac6850f0ace1b8c1cb86c5196e53d43e383070606147c0bf80590d3e149c0a280cd01ce0b0c8ac91510ff61ee42ea8799108144be0dc835697fb0fc48974bf3a4d61d140a8872b290a560c5fe833509522fcaac1c72b295218ea5fec50f08ca1d140a891992b0612a46558bf30d6a1b8c380889501be4adc5fe5199823615540b98c018a224e848cc4bf3987a26063b9922c8e8b1d144c08555216e2fca4c0d5930e8b1d142aa90b7093e1c7c4c089830c751d16090874506763004ac99594996f0cec0908cb6ab2f0fdc64c5595ab1a2feaac9c33b2a370484a7880f329dd30066008744996f1b8c1cb86c518db206c1e44c01867654042aa9269216e30025f9c33b024256345f94c018952127c63e4bf3893e2fca3a2c7450aaa12a49348caa8e8b15543a2926918da155424f90b7196e546c3e2946f073e3002ac1c4a9194942de3b986770aea42dc2b755818cf21d6a636c4a918d949fe379875a8e8b15540bb92690e89431e41887c48e8b133c1f7949d0d8e1b6408d855508ca49fc96a801302e614f48d387730eb6490c3af44dd8e8a137438d8a47162a28ac19781272b1a28623c9d0c706f1016e02d8145028e1e4c3da810eaa4f1b8c1978700a43728ac197918714751d163a284dd1432) (q (ReplayFast.packedGroup 6 0x5dc2b480570339191e30984408693116424a40578c8e0d242b483b902ee015c2838a2914c2574442980df23fa551c51a860d142528a61a487750abe28a40a8872b074e3c1a514c91b02ee1bdc3ba8b6f0a0e28a48e395d110a6037c61184a5146d28a648d81770dee1dd45b785690772015c283856717c25744429885510ae037c852884f14521ad46308a1f024e1b8c927919f0df9318628395d110a6037c611d2df0c1a2832514ca2925be28e25f0c4a514d1246e3ba83ab0de61d84339875d06862f84aa182b30d02557a1a4c3490c8f15843ba84a50c8d0d261a481210ad20ee40bb80570a0e246c6308f09056a0d3ca948c33191e12b419a95d1184631eca9188569e1304842838f092ba2214c42b80df23ce474458f92b7165d3c260908c5b183a2da4aad92b698c315a41dc817700ae0d2448d87750242141c37b8b6f18c25744429885701be479c8e88f09071a0e9c0bf80cb28513c262af877517c2562c59492b7163131860bb85690772015c1a486f70eea2dbc06e891b18c20e9c1e78bfb1876032c19a8f0898c3157c3ba958b2ae12f861a794c29237052448d8c6118ca0e7c1ce8be098c312b4a10491b82920d643ba81210dee05dc5b7891b069e530c1c6946f094a31943e38c612aba0cd4a7f5571894a3252a10c775136626c46649575094a338a48dc1490eea048428386f702ee2dbc48d95d118ca214c42b839d01be479c0bc91d12841246e09084a5123655c2ac5c1510e563c1ea97840506fa13c43c9865905660304a0182dd04f90d263ba83ab0de61d8433b86730eba15a41dc817700ae0d0c1a4954305661a04783955f8a7214bc23e848307de43640b182f305d6171c0d691deaa9f06e413a519f8a8e141c258919f214e210401c85a90ba6108c2f983fb2633209c43551fd944a4adc50944cd899a0b849e151938ab6557a095c113025538862f69318977f157c060865d04fa172c242460d829218323a5c1c504f9193ea0691fc8c8f12ac8d695890e3e464caa781770c8e4be45df46478c8e193cac484f50eb24fbc48f874b00460fcc71089a4a3fb168c84391fcaaff1bcc1d58760aaeb19dc0c8883d07a64e628e3c4a5238d2dbe8f684f516dd471e2838c9514d212b40a48cd1278631841ce83350212471a5b7cb6f25f155c625284ad18c248346284b6f8a7219dc24a91ed281a20f4a51876100d60f4c06b86970d32008432894eb0c2d246e19a86e3192a12b496f839d19a21f1c8f3880108ae4744183807316de072430982b512351836065860caabf046c38d553f8daa11faa8ec5f90889546e38f876723254f9e9f38f68a97f52fc3ae550f8b864432a84c151290953fe08491e0a9e33d0c0f58f58a9c700b4a64c5b120f951eea3d8f94a98f0cbc19d8a2aa69301349a451cb8de6472a451c8a3078d51ee7be83c11f454d7e1c4881110f14d6640a87dea6a313745b25303a606207a977d57514694bae7078f4303de3d62928c1ad03520c9a49fc397127d293626e8a4ca45707d4a2148038de6200a1ddc3bb077e3dba912c11521c948768e78f96a43706b40d58376a3e72c5462a51d380d207923e1c12707421f0a8e5c3b125220b149159300a3570e7463251a9913e4724af6516b8a7605c28a0c121211e05e2813c06b22813e2636392aa98cb151c8f94c2398664d74644493d8a8e5422446d25106d11f2e02f80268f93140c9a8450b8a16531a290c50b25d5147e0908127145d04f66429597191d016e3e4851f072614842b4805b2b86308c3e380df102e0f2415187cb09ba573409e488ba5de11fa09ecc5b14c204f45e247cb8f92016cae1852107721bdc1ab87ca8f931f2419d852100b60ee43b99393204e29823e4c51f00b61f24a7881212b6a28723e4c52100b61f241a287cb8ee63e523e4c77327260ee415589f70a4e2da22c6c2a51715147e28f833b065e016ca648a3e8a3f14842c6851f0ad2016c26e959d00b60484ac695d88a3f016c1dc8c3b147e049c2938555191e563402d893d0f8e147c0a1817101822ea22c6cb1500b628fc09095948a4314842c6805b18d2049c19791ca8b1b016c290858d067629ca2c6c05b2afe14862c685208d7712ac62d425b808e0294132947b04b51486283805b0ace570c446839318461f1c06f87cb109e200440b8853079242042b585210a8a319437181270f925774382830709ca1a7c2d381f70bb2109c35d888b0be531966328b9b18b6046cae54c238726052428f946f145d223602d95c3111a308c7c480df102e48727c4c50700b63e2402d95c310ba208490e4f898ad6148c925851f145d308e02d8a1d17f62faca66893d26b2309a446c05b2b9d1abe0668c228b1b2c5402d86af0b1a2234084850700b645ac0a4839309ae29bc2a190811146214c42a88570792037c852884f054645ec2638a0b09c61ab438285ed235227dc1a281b91f1254fc17651a9854a28728b5ca3f19324d7c903458d8d5e016c2c6888d867628fc53781490726420442980df2b351636357805b0dee22341c98149025645ac537854311460f141e482a302d6282cae580b7055627dc1a2858ca2d70e4ca3780df10a642042558bd32b9633a2446c50700b62232357c11b00b61abc19d8a0b2b9643be2558a608d5f141c02d86af068a2234a8d8a0b143a0ac4ac5488d947e0484ae4888d243a) (ReplayFast.packedGroup 6 0x449437582c522d220b438b86cf02a21784a4b5661874a06541f1559bab3622bab2fc789272159763c49392acb70eb40ca814b259e59660b786c38d86595e08b9524a6074c0c1e3528d87060e441e251cfa51a168a231c463239d01be03781e2acab1464b29c555032e15cab28c89b0e4e524ab27c5470a124c0cb15564d897213eab25ca2900b559260979316a43b048c19a813a8ef314643bc51cfa69e1bcca0e8326877748748e783bb1f0d1f8e3f18886a29b1b9c3b0457b8492092c00180090af6160c8a681b6ac8f17848845481896e12e42998535290159162de840e8533187414c564388d210b41fd5641a1e22182856c4ed062242b2b1fcf611f2e0d6c1b28f5e9ec30d6c1af8f60ac7b1874127523d887e48f2856d0ad03ca01b427d50d7a1ae06dab14c43d2c510d8e1b1907cac77005c0078088ac7303947485637802e003c0424f27ac6e00dc01d8f26ac6f3c9401c8fd8ac6b0c4ca3256338d3e0b02b0ac2f92c2958c60f6907c8fbf1f7c3f6962f83a60014126562d8a7a064ab15c32d1e0d4e0e1969382ac5316f430b52158a1a4852ab7c0792add589e1d691aca9cf017c2924e0588ca12f41fb94e71c09589608b80bd02e5588e07d810eac4307bc1008ff4ac3f39a42179064ac3b008c00a80c2ac37008400980c2ac33117c24c55658032007c06d53e7a7ce5592b0bc08f054a2e1ab0ac7d90fe650ec2c082c0ac270524093839d0301574e2af84592ba5584638f876722a554960b19524ac1f16942ea9438ac1b16a443283fb104e1f6ab05c23301095826054825cac0f017c0439605801e036aaccc72b2b314d16a5d9344ac07055c39591db253e0df2b00d3d3280a04b40c955ff832a57f60a594caabf3052c50147018a1e0cec38045bb87561bcc3b885150b7557de33b871f292557962488495083e035aabac0590512074aab2cf331e6e083479e54d38296063a9f3d3e7040607fc7c653e79eea081c7b652d98e3e154c96c52f78aca151497b530787624c1a9c0c6e306661f0a9a7c6f30ec54cde2aa819b0ae54c5e0cb907ea52f1cac3ad4fbf861a3efa93cc0290b4a11bc931c42f07f546a61b690909f7f085c0ef4f07871e457a18fc9f914523efc5d591a916fa533458a8b8516f6420418f8f069f7f28a47df8b7d299a2e145e68b1517164d745bd4fbf82923efc5bd839d260a31943569337171546a65d5959313f13efe7df922f17153efe51481490ad21cc402d8bab13f231941c691a90d6a1dd43798b850eba156c08d8fbe925724ac17751a9970e1cc48d48a8d00b62eac3ba9262a3530e3483f812f16f646a48415263871a1c741ac839d16f62c0c379835d27ce1d82098c131064142be0a880b9018242ba0bec149072605f2784c55f1e1148ee1db8b0492eb18242fe91de9237246c1a4856902ee067425284ad2476293a48dc3491452129453343498ad205dc0ce89750692246a924c15129a546be29d929697c313fc5f0512b8a024e02894c6352ac9317e18a836d225244ac12e4be3866a4922212c50d08492f2e091927896230cd45884bb58a064d3a5b7c76d24c52db637993169073141441c47dd83461f721a4c6e70ee247b41a4867725f213a41f8841f0ec21c9c06b83cf0042226c38b491b82ee15a40ce89750ee21424090923b12361f1c8f384a5095a264c4ca8b6d07560f3c1e98c4924962d643088711235e1a625b6c99513261b9c3b887610eba19cc29c91df176a0acc5df491b82ee15a40ce8975247604843a595e50292183496f8179019a246c5f1497582ee15a40ce8b6f145225d4afc95750f8e479cafb8509024205dc2b4819d094a246c62f924b16da0ad4309869b0cb22f2aabac149024255d2afbc1770ad206745148b6f094a12b46675575abbe05e24bac1770ad206743a58a292bee57e4afd897712ea55d2afdc4a5192557e60bb85690eea0672afbc74b145212b464152dba5b61d82afac0cb17f12dbe3ba8b6eabcb12942568c7cabbf03340658c20abbb02a4af755d9a56e30b2ae7c1cb1ded572632c8484ab870544a0155c18c221c5aaddc0dd1e2156d68f78138ab430cac1e4555b8eda48b2068c0d12ab5566e8e495d0a6db1424196936c8a471ee48f380df10ae148a3a5c1770ad206740a8872b074e0df4a42855f14061dd4a5f952f0ebe1944278919f23ae0de4159874a99fb151c2a18cfcaa170d3ca85524b80ee566a291d3bb0a46492a8ecc51523b156763078444ab370cc409f55918e5e19c4ac853f1803a008c1f893f0ab2f04840bf55958a125742ac8c4592bca482282bc33b067227ba82ad055085e415aac5c4ad19853c1e42e88210a0e049c19783972b7656347834941aa922502a7fc60529fd557e0238528aab70e640bf554783720baaaa1c3450489548e1cf8c2e8f271cac0a8837d0f26455c2789300a5171514945860c9e0f56fc783551387320aa40658efca9ff17e42d1547f865e0e5c1e4542daba2420464c5429809e103aa10c45d0161197e32f827a940712dc50143498cee0d228fec659090524ae49582eaa38f1294651519f82a20304ad050a1835a544a82cc1ad20b13c2632f87489e0f1b8c093885310ae037c3ff884f25be05fc1838705071201642ea942d101d3186840947e98471c742a395d121421cfa5f0c543098524fe1c9893e946f12ec25c82d49453))))) (q (q (q (ReplayFast.packedGroup 6 0x42042558bbd17a6578c5e2414580ea2e6c1d48145175214048b98bd8828b051403a8b9b07522a7c1dc8939126a28a408585bb17b1051603a8b9b07522a7c0a2839f1715051603a8b9b075604363ba8fa680eb01d454f8a0b024624dc499842717ae14242298bd909ca148c2688bd32102468c4298149028a051c06f8ba902fe45cc5d5832d26da4e0c09f8389021a49aa272c45317b201d454f839d072e2ea48b98baa88a7282c2138bd700ea2a7c19a85011752052496f839d260a47843e3852323461ab4084884f08ae2f4c872923f08622ef2213c075153e282c09191b917b20cd42808ba925be1f1c5d091e72429104e09186e3247e45b422b40759416109c5eb850900ea2f642688bd32102215c8f396b9011e0d4c20991470d5a4a1c0848453082a2eaa229cbd7032a4ec42ef4413884e249c5eb40759416109c5eb84ad177a01d45e98b110bbd01d6505842717ae12b45de83350dc614242b18123126e24cc25885432102496c429885710ba01cc03a80770ffe210442791e71042023c2099083247e4f3435686b70ba6042426084e5175219ec5d5838f06060f141b086b108a64f5a33dc1950cf513965058857109e48fc2f684e48cf70d3ca8593b102d65a9c7c544e5829611241d984eb09da580c0c94427832e282c8dc8bd9066a143c37181230ae6485403c879d22a219ec4ff842709c927fe3b98d508cf71dcc6aa45df89562f122c6c5552a4114062808a9f0bbe2ecc2c645df953e2f5c51494cd17a6420442980df2396177c5cd45019416140454f458d941615cc210850117561ddca98834f2add1406090833b13fd10568dc8bd70dce1db42808415210213445e94501871a4ad45d483911715105642e882110ae479c3b686e7230646e45eb850907920a8c2808b9b024604fc2c6808f00e618441a9867b082a09148cb86cf285241545de4501927224d42c6808f069a1402935c053258d460e49c893506520cb419b8b9b011e1406308876d10b219ec27486c10d9e14048d392c0977714643c195c097432ef45dd8ba117ad2eee9358bbc9767066c5d549ffab1a2e2a1c0d5a707621cac0ab9235253e0b141c045dfa56e2e2a2b9d2cb0ae6460c5dd4573a59627fc2ef8bab06761dcc9f18bb70a0a57345d985690aaa13742b98a9309da4494914907f177a2e3c2bb838d0d6a5a72b69c2a90aed4a3ea5d9300a26744cca0b46b18d6e1ac494751f98a1a47e2b68c3b5106d431e0a490c72c255b3e0d481a704795b36112944681574bec0559576898f152c26356cb9ea2081c79746e98dd217dc38b56c99c7a388c0f58e16a4c700bc9314b6d875620dc3398b6cad8f0074012813329bd5b1672b8e31053a379a280c6cf0d82477c8d392e6898f140426353478dce45349a3875cad873fbc77d829520155b06a2c956b0a6a4b9ab5fcf2f04063d427f5c2011e5d3f967f28fef06be3faab5ec30d28b15aee026840aad731424925c12324955ade0ca83e4a71f1f0c9c792b6ad6b0784a2c86f1226d450603b8149228150562369414a6e70ed454f45598ab21c7c9b956b3a3de4e0aaf2d5e501b95ac62de92d4ad5f04d4015807ea193175486456ad8ba217cc43487d9052e2192864c5f3283e4322898c04922624aa2b55c84d0be544b601c912cac2b03ecb0a56a980c20212a39c0fb28e55a9e024840d21ca44327f9c0411fe55a96021930ca73b17d49ce807ead4710840434891898200e407d8890ab430aacad046c58dc61b12b50c2330119592e398964aad3f140c35a8f072172549ab4ec6e3055242ea5f1c12317c54c3e987819ead373d1c79981ef1bf55a66289808ca7371dfc9cd5697a4fa14f495e5695a50213ea8adc6e722b55a4e15483c6aac70e0cab183c6ad230cbc783568fa162007401180da9abb360c6c082f91ab95a366c287371b155a2e02f9258a6631ad494352a58a2a1b441a8933086e70dcc952549986764ac4a4c53998dce4ae296dd39925b5476636891d8a7a706e49e956898236438ab43c84f0f9131b68f38c6cabd30cdcaf4568582420cdc84744db89b65742ac0c14918c925d61a8851b0dce4cc438b86cf0d8225d4ac046c38a361c5a0b6c6c302d95a0e0d681a90639498e2d49262ad03055c39583b306f959fe004800505f20b042c0c58103a958be2eb861f052e58bab3ec7d921e243242bf888693170784a2c898aacf728a426e5679aca21a42b3bd075203a0a5c802567581824442923d2470ad559ce1a9867aace30e0c5d351918036437e01080da97bb18743f14b87835a06ac1c04b839d2203846fd493f927e2a8c559839115412a8e1c7839515452e0686f80b496ff2fb4552839d17b915de4fc8b870ee615dc47f8b888eb70ebc8c845778aee066c2bb8555032e48845468b7f0a4e2e0484a84e9094647b45c14577ab9a1dcc5c0939116fe15d4297857709d61d6c33b849b170559be8288fe303da4012b36c6852ca1423e03b8505211e51bab35c109274559a683b86fb20d5599e98883faa7a70abc9fb823d00c64f4a246c02702b21232b32c67125f5598e0c380dcaa4b00ac2d3842f09820ff498c85f4a92f00b4a1d913320f9511601f823324a948062d8940ea2d30a2c33451258e3e15840a5819724021da427384eb09da1d6ca5d90b0905b055c0c694d3022e5494a22817101524f221d1c3a306a2) (ReplayFast.packedGroup 6 0x133e0ca80db29a5113e03a844f0f0e1dac473444f80ea015c3b7877b0f0e263c2b28149089e231426787c51281133e38e83ef0e0e133c4c2476f82ee01d402b80150046007406680d9121e1e1c462876f24da021c46f490f8f0e25fa46fc97b00f237ba03ac8df00ea015c24f81331195237e03a88d50f07129402b4361825e5a3a099c5190f06425203ac07500ae15941f783f306c21c741c18133072647140a487c518ca45f446f84d1137a12c42a588310e7e113c31c94ae91bf015c011801d0ede03641c180cd1e2104ce373807506c204cc02b88df11ea1dbc28c86e7068e465c84a88e9093623aa46fc5092ba22174410890f0722237a487c383078e0aa446f4133802a0094011801d02662f1448794cf2c9e23d2487c383072605248b08c65065a256a484c14923450d86366807511f604848bd80df10a613444e090812372272203ac07506c25294476895e92070ed4582466d8722251a1b0c0570cda01d43b5835906c2420442a917d2bc21ab4484890311da2452484c38300ae19b4840885d10420f14476893a92070ca419b890311db0ed447649038b3e4fe40dc890291db008c00e812f12790d86011801d132a256a03ac0570cda0cb403a83830a0a3c1c40c881b22fa479caf0938309820fbc3b6906480eb0e3c19681230ed6015c336850509621594a52814b1392496c2a19081233a01cc429885710ba1ffc8f3882100ea4e0c1e481090546500c4d9844f06c20bfc0e481f5121e0d4ca70476b8a321dbcb29466d8eda5954336876b294a27023b5c9bd0dce593c4ab866b0a3612844cc466d8a2a52da02bc9090cda26e43b785190dce1dac4b68bc5023e015c4c183ef2ca623b4b63917b0d9a1f144dd917d099e0d1c4da9239119b1ab4af0466d9212233402b898307de0cec5de88ed17a625b4a528197137648a44aa86e3099e19b25e9c9b712112ef6466805713060cec4848bbd137654044b689b78e5615540a88a029287036c858490997a652945e988cd00ae260c48489b9067626dc28489bb2ba221744108bd7128625b25ebc8cd0e56051c2ad89b526ba2c544aa4943a51a250a5e9c909137226dc02b898311da2ef4b2589ba977b233402b89832952564c4b64909936e2ef4484896d0e561b9c0a88a030abe2c54b63851b294d2ef64db890912da246e373876d2571242646680571306008c00e890911da246c4dd964f12aa265609783b5127b036c8e0491b921252944764909919a015c4c18149072631945de476ba45a4ae4b63466d936a16363e486b5112e45f4af0414782ae280a02bc14700ae2f344dd4057923626e40a3866d06521dac4da805702124ee49ba4057923626e42c689b700ae051c3c0c15102d654d40b7476b8b1a26dc48d89b900ae141c0a394b7279e23342768109127a47d4476466d8b1a26dc48d89b900ae54cc0a3458f8a0e4cc22c6c147084b066c2c641478cda26ec48d89b9028e255437188cd066a109447681952bfa26d4a4e858e884b051c33688cd137625544b6839d0292109463289b68b1f19b44dd891b137226d435a859f0b1e1b6c0a38955004a0b5446680150b2e0074495834f12120794042807717a638aa212c66d1376246c4dc83ef099e26d435a859f0b1e1b6c2aa819b028e255409385670dc6009416a80150b2e00743bb88cd26e20cd44ca8425021224ac1a789090c2e022c2f7807d1ce919b648d89b9028e25544b6866d136e1e042a988cd066a048c0cc91ad11da0e34a37819b0f8e4dc48f39215132919b60a3895512da589c8d6871f0ed623b41c692130292468c4da4147919a051c4db896d075223b40a4922f137619b463241478756051a5e9c1cb12852f1628c94de9237246c5dec6cd1375246e48d917312d9246e1a8891b11da06545ddc771134b0eb41f1491b8f0e26dc0a4891b12aa0e7463288cc92371e1c4db877106a20eac1f1891b09562692336c39f128519ae09794de80af015c0ca88ec8aff19ac2bf866c9767194ca9d4ba9902a1fb25d0c5a7085e44b25cdc1872aed2e4e12f8ff2971f157c0b84b8b81c63c4258ec0e31ba12a7e172870e941737e46fe835f1c012806006960493ff02848a4852493cf27fc4f38079163927fe03b807b142124e60918335279a47bc9ef49378c221a4a433c1a10bae219a49ace1903ea3ef23bcc1a7035a3f440d38fe306be4fa233dc23b26560912272c1450ed20514272819727264492291c1230cf51406196832f14111396280819b0a4613940a28bab0ef215a449a92ad140213743bd8a08926b2eac09385690efb0cb4ac685768ef315a448a891313f6458c3be8b8f00f224d43bc8b98926b1374a778b91232a2e32362c6c5103524ce1e489279f964852358d5410aed19ee03c850d065a177e636813e8a47051446e88db0c7514060a285530ed215d2272c1450ed21c7c93f9153245e2eac2b485770aa642dc27286810e8d139606e84e5152e0aa495944e5a91e0aa477f44539c5e42d40424427867a396a20ac6eb069a2eea0a2cb8b028a2f5c03a8b9b084e10545d5819b0756462c3bb8ba9073e3e9a213c14517ae01d45cd8a9f26e6592220ac14517ae46e45ec954d1415051e0cd9232828b282c0a28bab082a01d45cd814717522e4cad3414797b22e2c0a28bab0722282c19d8075173624e449a82a90792207c8e486f3095a)) (q (ReplayFast.packedGroup 6 0x672010c0170042008c05090ea9367175ca4b49af81de3a8a4d6c1cf220621821b8c3712959268e21588c2933f055c99646af81961aba4cec6b52b6d26660dc8f18932b13e48564991927e2dfa4c7c3b32c0526160188110930700bcb06431f863e15da281c54b0a05230e01d88c292ff143c90e497b81522e6a448c5b3112125e61d296b692ef16bcb21496f872e2a8a4a0c02312810ffe2db83fe92db117cb32496b8b6644b24b3c22328e124f61f9893c80b71cc402d49638a6646ba4afc26b2941257613893ec815f02bca7a4957a94600524aac2a91755254e091955c929f0abca9c4947ad0644124a1c6312b0d23f6006956c8a07140c47e415b82b6475a4a0c021264d1f7630e87dc927b4fc400a493b8a12481a477c54f18011e5608d88ee87ff00ec1ff406d83ce01b43ca490f844a512a476cf7d1f2a07cc7ac48a38292151c1c188a2919716ac01b93b680ff04d403f48c98abe156c88648c38b6e4e940cf48a989521902453c049082211e49e0930c8f070a0c04d94628cdb21cc43b90f10fa2518c00181b68cd73f540fe8fba8c2b5a6c33586151e5d19ae0fa81f32d9118560ff8f4a8b2f165c30a88a9041a082c71446158b2e388c7f6820f1ff1165e2cb861503ea07dc72946158b2e38f40fe902a8b2f07cc0fd81f91c8905560d5800f004602a40aa436185160a2478b424b84963d541428f4484970a2c13f8f6483cb2bd457e86b515f5051e142861f06be092a02bd20309f2476a012c39117c900760dc92e0802b1e0c00a801d0cd6009426e866d135900964db8015804a015c00a84a512e50056251801512cd036628b9336803b19ac01280d91186143c00e897306c2052c2aa81972bf2051c4b1833b0e3e49f44bc8615129e25bc371918f25ad051e1b08025003a03640cc897281b300741b0866b136e2354a5489c901b206541d491f512b613b43718335296e26f4a4e836101b206543c040d9936e00741b094a9139219ac46a898d067603644ad86e30246051c4de87c9112a1ffc1d9840505720c0c1ca8946828f156c0f240d981b20d8200ec361028e00942cb801d095a259a323c6e3024621022cbc01d0cd600944618597114e25e4323896f07524d744a748a7914e2c244b748a78a0e59ac9434597804a19ac2cb896f0d6a25e4b35802512de420442b91e70cd6230c283921d0752253a2cbc6ad07de165a0a3c3610cd6141c012805707de0fc40a3896311860cec45388cb00e6243c2b5885711da1ab4464896f0a26111c26985ed2b8d23260a3802512c619ac47686b5119123b63358507004a243c2b58857109e549c476894e9197232c487c5471191232e19d850707de15ac92388570212213c8f3915d22b225bc27187c91191229e2508966828f1cac0a3855b0cda529433588ed00ae12744d9895311964d744d4466b921e19ac0128057127604cc99e88a712d524ee4db890f8f0619ac012805712e619b44d6849b267a2672479c20d040e3852475c6e70eda4a5a464d4a512f1231628d8446914f126c4b3478b85521dee1ca91be803b008c00e83a5032a036c9d4476f81be214c9dd466d8e560fcc25b8151263519ae4538025136e25da0f2c72b028d0366011801d01b648d2012c1e5004a229c06c819b0aaa079401280570f124884b2e877b133d157676e8edf052e3baa0f2c0d90c5e0792267c121211d07963c181e509ba23120f2c1e506c3015c46e859f093e23aa0f2c1e501b10c3e19783c881b31e0c2ae8015099e19b42ae80150ede0c3c28989bd099e23541b0833b01b258444e483830a960f14869878a81b315741878513137a133c46a83610676015c011801d11ea067406c80cd2d0a3b8c1a2890c861f133c46a83610676015c011801d0de619aca6f88f5033a03641c980cd1dc60c3c773476f86c215742678783002a256c46a94c70a1e0fbc1f9876f139215849b189ad0a1e1dbc4e484dd294a23d23b7c6e307de5a4440d884f2a4e1f2435689bd0b2f144c8e6401587de00541f8801d0a2e165c3b74361804a0d84453c057094a271239fc38f12110d8601288d90aba458c26780250aba015c32389bf1396152c39f88a71162037c41091c511ee065c1b0962b12b91cfe2aa89cb07061c741f783f30e7e18e423e88c891d31b5c26a455d80ae128c2ae48e78e62563c27248c9893e26ba3bdc49b135d15763bd84cf004a267c2b488e711d213744c8855d134655f446448e7804600740cb87732ca613b44a1477b80ae1dec252899c8ef7015c250877a91bf046c94d477b8ef623164d6859f12591dee24d80568edf0214221476b8a1e0cf48a046478a2652da30ac511296d167e2af83ef07e60304ae4459787de0fc42cb44cf8f06133c4c645978a2e191a267c77300ae155491084a312f5113e1da9153025e58b2012c057094a00920f2c3ad003a008c26740758a36165a012c6e7089e01d41ac8057002a167c012801d131a23543b8876b075a4e5429e876f05aa1dec28d81e5010a165e1aa932283cb146c4ad83ef07e2165c00e84470c2a24340f280771c5a39c417e8e4a8ef7113c3738075131a015c3b583ad0ee24e5429e876f12b6235400a8023003a021c4ce807901b6251c067839b1bd51dbe011801d025e036c0c9476b8dce1dac251935713391daeb63851b09462672383cf971ec23e022b2c14911e5) (q (ReplayFast.packedGroup 6 0xf4139498396ba260c69e4b5d900e12d4a048d750b6e00ec0e78d6f0472023421081b70faa20ac1fd846b1801260e11181af130635ac1398b5d179703ac6974b5d900e00f40e78d6f047249524c1c223100e12d4a048d75007616dc0db87d70f3604240e78d6f0a6e14ac4c1817300be00f4b0549839aea34bc0728d1b04de35e423494510d0a35ea444c4210119201e682880701d234ba403cd05100e0d046b591431ab607bc01681b10fae1e6c3ea882b0a6a14cc25c84b7096a13bc34586851af235ec24886370b6225dca28919129fe35d423290d4900f34146bb84311aee3414016820903621f5c42685ab068235ac11181cf1ade03bc0748d1b1a5e09bc6bc960f0be6356c2e7821b221116e6a0e8d7a87b30a2c91542c18bb616e2111c3d91afe0b0435682230a6a14ac346874887b30f646bc82c1028a1cdc6b8470b861a512236fc42f13050b0616083d997b2088a160cd791afa088c15181cf1ade14dc29a852b1afe1c2c1ec8bab05ce0b6c6b88d3d1ada0dfc01b885f0f9a1f4c3f987b510220b0427283832ce221c4b11850f2a4e489c4508197104251fc54842c18a6a14dc6b78d7d05b60dfc6b682e71a7a35c46bf83d917561c2c25a82c1070659c45d2887117464d74b1142c1854635bc6bf83d9175635f417382db1ada34f407d8d710e1612d4989811107120d6c1e4881b103e213c8e4908117aa42eca9386df0581195629b852b02e5088e6b58d71039e35bc1118d770406023c1a78bab077a35cc6bf8e2b044635dc10185ab1ae2073c6b7808f069e2eac0d987d7109a1e6c3e987b50f9a1fcc6bf8d010ba24ed42f886550d5a0b9c16d8d3d1ada00dc40380fb028a0e0cb11811110e22f2c94e46559ae235bc29b8535096a14ac6be8655028a0e0c39b86b51af22e8c1bf82d902e610ac76e46558a6a14ac3a48421096a1954ad2842b1ae9201e3988741111235e2111cd711afe073c6b782231ab607ac0478239069e34145d5802d077a35cc3aa8d7b051648ac3ed87cf0361088e6b881cf1ade088c04782011a0a51941868d73077a0d0c5d541cf839e356c7148d6b03fe2d7476f87d3100e39d22dcc4b9096e16e49994ee387aa35fa73acd491ad603ac6978d711ad60f0403485e103c6079c11282f51a0a0cfc07681351cea346a76fce291ad607fc0d881b31dc616c46bc4b5d9c5235ac0ff8d710782073c6ad81a9065206bc6bb85ab03661f3c3f88edf04ea2eac04782ad1afe09147738d2f0f962d72773c28d1a920f546b94edf9dbe3522771c4b5007600cc6ba84111a353b7e7148d6b096a3b7c2088b5c9dbf38a46b58d711aee0f040d784b51aea3b7c139810a9dbf058c69e842b1c5235ac0ff85ab03661f5441581cf1ab606a425c84b7276a25ac6bd8d7d0bca4cd276ec4111ae938a67148d7b1db31a1c6bf4e7582c634f2714cd7f1c521a3c6bb4e299cea34141028e289ceb39d433181cf1ab60ca40d7853509e2018ca248e150ec539d60e78d5b043e35dc0f4821d1c531744682802d24ee1f5c42685ab2871385618a90fd05d535468a180e11a5d2f663468d7e97af13bc273844096bb03c468d488b9ad6346c43ec0ed1a0915e62178b5c86030874a2341cf8af212d40e785b70b6216ac6ba8d791aee1044a048e151a35073e2bc888b039e26dc6a441cf8602073c17c8d6d09720bd425d82d51ae20d643e9881110fa35aa445c1ed0602222c6ba803b1a5e0d8c6bd8bd90af1073e0e78d70868303cc68241cf9a920d0468d8301111635d401d87d3100e1f343ec81ed1aa20cfc0b18d3d17ae04d468287cb1a5e01641b19271039e35ec6bb82890d0a35aa6a8c301111635d401d857903da38a21a0c301111635d401d87d3100e15e40f681af016635c473a8d7d1aa20bd46a48e29096a0d0437d8d77021609cc345827a9aa335240f6857906021f543e687d90fe61f4c4458d75007635c425d84b90f4e35446b682d506b2204471483849ceb07b418087cd0fb21fcc3ea87a7111635d401d8d511ada02cc29b852b05c205ca714c3c11ad635fc4db8d2f06c638aa6a8d67f08d602d2445c7d7109a15e40f68d511a3638a470a84b5281235dc2ea888b1c5f10842f9488b8a6612d4295888a9c571d546bd4e298af2010c70acd051aab03840768d2f1a9226dc6b5488b9116102a6a8c7d7109a1f543d081ed096a01246aa8d77281259146828421005a015403f8d509aab12d402485d50be617c421086fb25e235f26a8c5811a790c066a881ed096a0c022bcc1ed096a15e43ed87cf1aaa0c062db85b11aea35e420883011a3535562bc87db0f9e3546b188037006634f4600cd1b0b03058c6a445799ae60bec0f684b50b021fcc3e68c0124e207546bb85792c6200ec0168d7518db50246824c0183da12d400080552c6249dc68285b71aee50246ba45819ae235cc17d84f1065213cc0e4832503da14dc29a84b909760df416a8d6d06b60af415f80070b011f2e01e84b7097602843e54bd98eaa35fa5ebc32921412f4e69f81351a0d2f16273853e977b175ca1893590cd12e6eb0a879e96ff1744016820908624eda582c43128212a8e255958a939711b46e149c9896a55624e0c4f50eb212424dfc9bf1da211b483d49bf88d211ac76c49bd8152035a4dbd663196e26da4ddc55f090526e600c801f01ad26de1e989b5830e) (ReplayFast.packedGroup 6 0xf045d581b9038a0e1c3a4874705be07542bc8d77041a16e40d78d0508622d222dcc0591aae011c0d384b7096a12ec27784e700c6009c04480bb1b5a11022bcc6830bc252021c3c07f1ad601646ab81a716aa082c2fa433f9a7a0bf402c8d5705ae35b429a82e51afa14ac3a48145044601642bc8d5685fb34f411180591aae12d42088d7505fa0b5c1728d6d112235f217ec22300b2355c4ae82f71ae201fc6b584f109e635bc1e082fd05be35b41c382191ab60c8c17c833f18890e1e69e82fd05ee35c403f8d6b1ade0f04682813514960cfe3a08d7e85fb35c403f8d6b1ade0f0411184b5082235d417b8d3d1afa1e7c2608a4485ef34f402c8d57044612d41dc85b91ade0bdc16f8d7d05fa1e7c19f8d7509820e1c1388a04870f34f402c8d5705ee0b7c6be83b90b7235bc17e879f067e35d42608535096a14ac3a48a6e867f01646ab82df1afa088c6b8807f1ad612e425a84bb25c610442328d790b5a191443b8879100a20441c3835905aa0bd419f820d041631b46bb479f9ade01fc6b580591aae069c11181350beb34143e58bca85fb35f41dc82231ae201646ab84b50e6e35e4138810b1a910bde6b88d3d077216e46b78d6d05fa0bdc1ad910110e116e611180591aae14d429582d705ca0d3c6b68d7d12ba1d246b8822300b2355c4ae8d790e6e05142bcc4b5112235d406092e28447088c02c8d570af2010468d807f1ad649540718d2e844715e411180591aae14dc29581b9069e086411881731aee356c6b780591aae13c427984e705d20b746be87151ada0c8c37d82f9173115e603f888a85fb35247718d72844701fc6b58d7100b2355c111800d038601040df808f1756341410781f507820ef46bb8d5b1ade35cc1869468844701fc6b58d711a3601646ab865505ba0b8c6b783c1175606e40ea946110f907566b78d6d00fe35ac27884f31ab60c8c0e7c1f305f22caa0d7c4ef09ce112203fc0591aae01fc0dc81af00b2355c17e807e835f01646ab807f04da35e46b8826b1a3606bc68285370a6a14ac0e78d7d0e921cdc0ea822305ba35b41bf8b4706b635546b9422380b2355c111807e83ab01646ab807f1ade06bc682826b1a3607e41088d5b1aa235da0e7c0591aae01fc13585370a56508a03fc0591aae14dc29581cf05d201fc814817280ff06bc68280591aae073c1748d3d005607a410a82270456356c6b78d7700aa17542bc8d75085e01fc3cf87d903aa0be416f8d6c8af3015402c8d5705d234f401584b50f6e108416f807f173635b20e7c1af00b2355c25a84ef09ce35f40e7857903d20854113822b1ab635bc6bb85a70df616e422487b68b7335dc2ea8d0500aa01646ab8d75085e17d443487d903aa0be416e8d6c8af301646ab804b1afa341427784f109ce436417181c71aea35bc2df8d770e2a111c37d82110af1073e02c8d570a6e14ac0e78d6f044e16e46bb947902e516e669e80591aae073c6b7822721b235d426081af1a0a12d427784e70bda10bc2238bb6839f06bc6828d3d005601646ab84b5026a073c0f482150456356c6bb80550baa169c37d95251aea1edc210939c839f06bc682813500b2355c25a90d91aea13044f881f90422356c98a8d76835f06bc02c8d57039e069c3e58654839f01646ab81af00be08a487e41af8b7235bc02c8d57045214d4278852b09ce073c1748d7d035e3fcca3685890b8a35dc38a8d710e9235e437d8737100e2de20d7c0591aae073c1748d7d0b7201040d385370a6a14cc25b84b5097614ac135826d016235c43a48d79004e1cdc03181af1ab635e468d8d6f00b2355c29984f109e614ac6ba848508de0b741918d6d05f2316a0e7c0591aae14dc29581cf1a7a16e46b780591aae08a425a84f109ce3fcca3690d90b1217246bb8d751afa1c5426086fb16e6201e0fd944b1ab516e602c8d5704520b946be82e31a7a16e47f990d90b8a0b5c6ba8d791ae235b439b88908b7301646ab82fd85c6088e29b852b039f09ac0b941af89064b8a02cc4f109ce073c6b78807130635dc2dc8d3d007e0b9c16c8d6d035e08cca2294611a5e356c0f88059265e1f343ec943124e235ec17a82fd1ae60f341ab87550e1d06be2dc8d3d044606bc2c082728b7300dc4c18d770b56201c0e78d6f0b7208cc046842112d6356c0f885d5276d25ae40381cf1ade08cc046898309de139ca308043088116e60e78d6f100e16e46978037130635dc11181af1ad609cc101803d03621f343ec896b17b2356a4b5c5d52ae916e64038223039e35bc0d784ef09ce017c2dc896b04e600f492c93e1257525ae0e78d6f100e017c4c184e7046658dc04690cf01b516e60e78d6f100e25ac6be805f006e12d402192f10842582c4c18d770b56201c0e78d6f1ad6080c0d887d71c5221346ad9433044216e2600c0432a1d25ae01b89831aee16ac0db87cd0fb2201c0e78d6f12d635d46008d5b1c5208cc6804e29930635dc2ea81f1100e010c3eb884d0f9a1f6411181af096a35acaba8d2f1c52103c2108b5c9c5316442e187cb04ed34064c18d770baa07c46808d2f286255d46bd8ed91ad53406403804324a930064038043039e35bc5ecc22128c12d762d581f10baa17ca4b5c223006e260c6bb85ab036e1f5441587cd0fb2201c0e78d6f035e25ac210808d03d208cc1108d6b1ab61754aba8d2f2576)))) (q (q (ReplayFast.packedGroup 6 0x42b609783b50de64a5416c832688c70ed42314f6185623d8284ec6f30e560ec46824463825e118c91a509587220e3c5f4508f8e52582283dcefb23ba402a82ac3b3212d22464488efaa0574ae41d984f924093fe67a38f7503fa37ea056d091284e02b2301c3470eda1c442fb86031136477c9554feda2fe57427eac01b0026021c84e4fd183963fd27e6d1df25cd3eee039867a9f17454c29e927c9f030cb492293829ec3194c7aec6070d351ff6154850f06760e5409186e30a460f2455a90bb102e206c3ff884f23ce0c1ca769383249607342d394732d561ff279bc45f0c6d33a6107924086431bbc19049998c222662673cfb304de3a82672c49119bb14e429d837a995f1dd46a44a4b949652fa1eec3dd20720f4c82e43dd87aa0f72644c3912d2531560768f6c982f0ed4525915296c70acc1f04ae785660f9a52dc3db1f2d0f761ee902e9353181ca7591a7269d269e8b29526931f0e540e5832b2b42205c40f87ff23922c4c2b54463858a1cac231477780e612861219457047d066608491f881a30664672877715ce034465784a1191245cc6738a290eee2b9c0688caf09423224086877715ce12846448b15182e0e8462a44a194b61ddc573819919ca1284674814918ca0e7c60b44a194b61ddc573814901a232bc9178c55235a0e3493787c71002479c60b84a119ce25fc9c0810916c624ce1a78952894306642508ce48eef263c6578777191226a44d38933070618ec674498f9352269c3c4c7752cb51dde52d83b31352269c3bb91e9032a13e49d49681131e02a4a7492808eef47cc657891b19ce0cec37181230766101415c8ab5182d1af61d9872b02ae13dc27a84ef251e48120ccc1990eee32bc3c48ae70d7a33a47c08f36833333740cc8caf0f122b9c35e8ce91a923cde64483831265352690184f9257133763c4819715cd2a8e3958aa2998715540cb857483331e240cc8ae68f131e2465b8cdc8f133d7465787890946036466146bd94b626a44d38d4903321af49178bcd15ce339c62a8c89260a1ab496c4d49995e03448928ae69547055c1d992b91a92425a499c0d115ce305c1548f6119120e445518ce50aaa065c52d922918aa0cb409189332592330a551cc171ec232241c882a9078e206440f917d23922a8c79b8ce895472a8c2a391b52bda1ab43b28ce69ec303445738f811ec233927c0c3b30e56052c2aa8197262e015ca6984f329753d8679b8ce914b61424ae8885d10425a4c1ca91f29e6f26a44d3863a81a3034452d44a19352269cafb8d5119ba128466140d19eba33944d489a71e6e142467380d101be214cae88ce91aa23d8466140d19e6e339c09091c5191223ac60b867701a233727b0cf5d19ca3cdc67395f7094233727aecf5d2372339a7aeca5b1e6f0cecaa08c169e2f0d1c42c4eeb83e2388a773c0af06e10ffe98783fe9dc7066cb2e4edf9cd23f8c104906a9dbb14249234ed98a620dfa73ac4e909d617aa1f9d01b05223be21f8c3f107e6124400a4e3585964462715c5fb0b4538a634b85db0d353726090925a9aff0a247f34d7d8b7e171434d4d7ba9e23df218dc31b062a1aaca0d40ad815a062a446c149111a4b7a163c589058d04361d3810c8d871b9c3614d799af25b2c7a54d799af23e340f68f3c9af307c40fd8f369aef12ac5b34d7580f229fa098c31d0bca04c26b9c5e7289535c617594d102de00649244a6f84c24f2a098c1e103c61bcc09847078e0e58fc537835d1eb935be16c816a9adb1b8ca764d6b9ad608141058fcc9ad740ac1008fd49ab751cc43283049aaf552458b4d558e5652fa6a8d1b30ec92ad6154839529ed26468f38953021225fa49fc93f13222ad41cd83a115852ad6a918ab48e8f27b471a8d508a031d1c2808b989aa30cdc1958a2c9a9313c49a24d4389462daa3b2c51b0dce1db43b24d3d86aa4b94388499f8766267a697c5af006a0fea68dc0a901b527d64fa80eb01e6377a4facdfb01d23b824f6cd1b13da38d44fa4d1b9a362cac19a8b529a370cb471a8b369a0b1d8c343875c9a0316ac104907c98db1e943e8911c988b187c14b824c97b314542074bcb835646a4a414b9b8aae43b2536c067222d1c0e536870309fe14145384b738baa1f8a537d63f1efd0d9682e83652085292e3938729234e05d2522c0cb0ed50d961b2901c90f321e471249f183b20c924e5d109064d261e0a491aa80db179c036487990f23ffa4c1c069278d25ae976900491233fbc150903691170aac593487d83fa40ca43cc2091f79201e2d890d70c8120162d8941310bd074614581d08e8b14d43a2479f9a86372c2608dc28e8f0cec28089fa86830a2c1a046458e6e37222fac2172d7916e625a84ef09ce543cad280430891160623589ca8af30c5493944b78b6a06da1c3c21928950d060f982f903a3175c0e8433f902a199a17ed473221e092217bc7e70fee51ca111c7371a2107561429434835f0104116808480ff4c642f9405980b216041114059844635c403f8d6b00b2355c29b8535096a34f40d781d507820e0c6b782d705ca0dfc6be87371af209c42088ba3098235d20eac2f700b2355c4c381af05ee01646ab8223008e35c403f8d6b034e12dc25d895d1af21cdc5d58d7d05ca0b7c0ea80b7004e018c1a041af85ee088c6b8807f1ad601646ab81a70a6a14ac17e833f1ade) (q (ReplayFast.packedGroup 6 0x4eda00ac28d0522246c14682911a7a00544b59050802b00541e18429ada640e21e1c32903d236e46de82a30466089c11a821b1cd23f8c835900500aa00b42d585d524ee1f343eb87d9109a49c443285f10be60e5421483c3102e191c50340158766415490d8677002a355202ec5d900ba074a4b5d4c714e20cb463346e991d619cc337872b230a459c5d98bca87bb44e4788428d851a0a421aac03d02e50a36936922d06aa0a341d3905d22e61b241d083d198321374614428da0722ab41538a8726c22ab481c83d120ba0a34143828f12d50f465569039250e407455e82a7150e2a6c1c6836d1f460f3c1e889df066a2bec4cc81b92a8e184437481170a364b721aac35524d90f4e33b88ea86ab0a8c15a8fa307ae0f4c1ee905124360d5484e9161074245cc3645161a546277a1aac95716460d5450c833117cd0e8e4db8fa286ab2ab460c84dd074630a2148c35515560a42574cae9011a39a46bac07722c1307e0c38fa2969303940748ecb253239a2148c35505220ea41da96d120ba19dc20a8b49072256c46454b499832127cad74415ab5232c2148c3551f4606541488415030e41748f0924117cd10560ca841515e33c440759038882b0a4415184151e222bc492080cf1692299462e852319992d26788867720ea0a74150901d200a44a424c841f2af52bc65fb8c0f17ce2bc450c44159e220a44880842116924904067905d14ca31740c2832d20a2105462e8dbb1a7a2dac373851b039601b48024b49983e3062148ca47180a31d4620839b20ba061c78880cf197219dc8809075194e2d2414882a100f240e4802821d1cd12ba604689f315d239a242dcc41180a515442d8b5095e30e3c2914aab832e3e8a20ac1e9046a08cc113821b20d639a47f190050b56505c9d98b5c86ab0d5420a4a4d949a2952554caab13ae01ec4e64415a39e49b42aa9221196e03747888aa515522bc420a808d1cd2032c4f34af181960334aef84dd18292aa606e8f1121562aa420a808d1cd22aae03b8d749553037478890ab15e20cec8288aab019e127c5544aab81ba3c448558aab15b60aa403c90392d4239a2552caa50196514a552cad7019e2a92493c123065a249c1e2522b872e48aa5a4c08d169239a269ec747111b0d5c8284787a6a22dd2364cc5709ba319a1aac88d0f0e22341aa8fa30d9234f406e8f11248e184415a91fd0d31491e04680e91cd134f649e86e72bee19dc97c914d0a721c9c394838d079e0f4c1ee83d1248e18447ea8d3d24c21a6c27485c109321984a7e894ea48f0234734820b13e6458603c8b5a95d301ec5294355911a4a6c4ef8ae90dce4a8c308835500ea0ad4930869b15be1454ad2916115e92236937888d248e563c5ea84dd1781491eac78a9a911b4ab4923929725663e8c93f8cff18ce1c741ce888d07ba4a1c61452b3aafe19dc06e91fd1e2149fe26e927ea55b277c57d92ad253755fc33b8aad15de037494d52ad957a0cd4828834f25472a1c03b8e69150e2af4556944910b54a6e0678f10a52f322c26e8c9aa48f491c52e528fa8824012943c27f05060a144b5514b8c5644a48a5825ca39f24fc8e7527f98ae0e7419a83d0a4fb1ad4a82526f83363e8a88ad129222949b60ce8fa2a1eb43d40ea526b94ba277c923c4dd14e13f066398c770d6a31e252dc1f51f810f469238a5b07a25132924c2932015491e7c3905107aa411a5a4c07900ee2d2252dca5b20b9473684391cc8f0b0acc3c25245872a2a32920d1e1072230da4f8c6f513e148763718123243948e60f58fe2a46706e4158823ea457048c19d86c5078948761ca830292d741d44b58f10a4271b8c1978704a2330b1488c5205a9d6181c8dd8762a3fb032c06695aea3e7187c02a85d7052e47be0e993590ccd47861c7839517ed477664489f8a3af288c1fb8a24a39f0edc82e50bb8dc60cbc85d4d5587663d846aa51cda6ee0df285cc3c521721c02451c393114546ae3b691aaa34f19648d351698bae45a21f8c3f12789472e2d294508e8f0ee43a34021801e00824cac4f3132946fe0fe960e9a0300b46804d2f88de34ba4bbc02f12ed3efe0348fbe9283005c4a051bb8ce619bc33b80150b45104e2878412a3670d3c9e9482da43620b2702c4211c0946be210956e929f0d3c4a751ad83fa5ab24bac77112e946ae1f89678a34f14bcb3a515b8eda456a323c50f0c8d2eb614e944e96db1dd45b64b838ba22eb258ed36f1706039c58e46ef8dea1bba8d1cbfd08911bbe27a86ef2545467624582a1177946660718dee983b0e4460e4f37abbe2bc655780cf15e13c5616581529c5740ec0718f148ce319c41298f3693531bcc09783b524a226a25c3c87b0c8112865c384a10c0e38aa2acc7670ab12f2e13e8279038a09441298bcaa32b01dc6ff488b8552222a229c4b508a546460468e68a31f01dc19b813ea3171ab48c1c2a922ff0e4439e516d8cee524a849d087239d2c4e37583470e29134e8498b128807100c2695165871e3e028b1c55123f945861fb9064a2bb0d148cc5117a22e0bb28a8c2a9185145260378324a28f0e54b49514189561294629512d89da13e4387511d80de0c8a88cc1b9292a445e8dd82ea80df13ec2f3806ea20b0cdc047510383b208f2880c6772135435e01d8806a19f5ad480243bfa0ba0efc82850b789fe4c0a85ac2a91711) (ReplayFast.packedGroup 6 0x80c13f8b04933336ec03189990f492c162d585d516ba21a443587d90f9e074c000907c933306a42f290a91766489435294ba8e43307cabc466184065a94832842b0c4d185e134901d2802419430b867d20e9185e01e8dbb0c2e108421b843f0c4e07a40ff81eb20a24014b1a96a909f5189e25588c28c2f00f429481e903d6022403190048a534e143e687d921e258bc8a290051e220894a6b40538aea09bc029895d03d208543409075200a011c29480c3203a59dc050861f1e22122c5de40539fc6014c83585ab1dbe39a42ba826f1b765874b0d8617088a01242e188a711924aa420c86270e42198230bc43105221a0483290750ba217cc43588270956498a029c68b0ae900be186905c80170a3400a800b007a014c017822904d658dc061402fa0e23f8c017861720d607c4a6290048c2f3f8c0f485b12802419401d84690c2e1084b334617a8024194234803d1b7e407430e94d70d0a3c44320945b20e90c4e18984fa805f41c42d8802f20d6185c2108691288240145ae886b0f9e06ca30bd06b20e200f46df901d0c3a487c158869129ae510430b8f10931b1f5c426943280a70a3400590712072014c4c681e9133241ac0fb820d200a414403181ae933300f4a00946d20ca09942d78469203a1874320887321e21e0c4cad2551e21263601e8529203a1a6c81c9071280208c483284690d2e2aac58f4053a072002c1468dbb1fc6014c0f481ff040607ac828906b200a018ca329635062248f4a6a40538016014c00a47a581d63c421e1c4691185014e8388fe30d3600bea00906508d212b4461400b851a39a41e180470aea09ac4af906b0f4a07a40fe8211205243640e3900520a241dc8328589090e0b5c17183e9005e442480e90431e5a3c440d1809b01f62e84029800a8f4b41c44af906b04d6011c6df80c3203a028430e8f11011e085430bcb73200916de13f85d50be621343ef4575931a40e21e1ce69002a0a341e180f320710f0e1e190708873174433243c39fc639a46dd83c320ca01242ba81e91dbe07bc10296b1087210cc802905129b617844ca9121062655aa2bac0490b6239a4a7187d70f3612ac6df85750c810f0e7f185b11cd200b49888976851b3b2c2db9065051a170c1e187a51332185a555c28304fe3c44802821928391e967f185b720ca0f0ca00906b1d960a3402180150c2e16ac765803307ba2aac3d287d120fa081c0f89051200a018cb054aab895602d2146c5b720ca0a342108ecb20e20f0c021940108da41ac2d28aab25c6185c2e58b93203a046c574c0970c3a3cb4320803121cd2aae83590711d963f8c55590050d360394788821d24a92aae0f88b5d276648024b3c25f01520de22dbc5b712d640e22dbc5b70786259c83885c58b8a26661368ff292cf16dc14684211d9611b4697882b10f616bc2ec9451012e024c83a901d1e22097c94f45b79d96185c765828d12ce41c41ee8fe30b6e108423585d892f33c4489a91448bb300d42ec49679fc616dc01a8421262234ba42dc0e122863c423eec219287d0a36765828d0c2f03c481c45758c3a4072146c3c30aea5a9483283c31d9615d4146868b20d60f7401a842b0b5217665c083fa8aeb0f0c765828d002a15d434884ad094a19dc6604575846e02321eec09701260f7480e43c3885239a2148c5c325a90a36236846b20e25a94832423583e241aa00ac015046a1554910808d1cd20a3414890390bb2023a148d26f056d0a3600a82350aaa0a44910808d1cd20d6414690390bb215d432986170fba25741e147dd8aaa48840468e69207217644cc46178aaa48840468e6904d20f0a2eccdbb040207d4105820f1fc64014828906b28ea17842df83110626185c28c806e8aeb0a4400a8235051a15d42aa92210d3635f447f8e290c2d15d68388555244202347348fe304fa538c3ea882b1f461554910808d1cd2058c47792f512ee4192146c55524420234734828d0d021a2c137826d20ea41ac7658fe31dbe2c12146c555244202341ac9071051a176480e85751cd23f8c76f81ef040a4014828947512ce46da2ecce6904c210a60778eca851b41c42aa9221011a39a41ac828d203a10a42bac26b21e63b2c3ee9064885341c480e861d0aaa48840468e6906b23f8c13d94e3016e1f34878963d01363c442ba8197136e57bc82e93f320090a3683885552442054412f82611fc63b2c0b985b129c61f543eb882b0f360a34835927920ca2fccb5d428da0e21a1414689bf28a241d21e1c0ed1d9508d600a82911556176421483c3196e08d2214c85b0bb210a242dc5d90aaa05446dd885b196e566242dd03903d20d6442d865312f206e44ccd01d207215549108fe304e602f496a9065270a1f3487891231e224aec4c6c0f31cd125e6134896b81e23b2a42dcdbb2a9e155465b8ee68bb30ac42aa8fa30bb20544a3b8dbb02b60de22ecc2b10aaa48844db8b491e210f0e0cd90c0851b16f4b5890fb02e508d606e8aa51e21086e52689d6802b0a44916828d052200541d281952cc225e415a94d305662ba45d782d9243205ac29693c913fe028486892fa802b0a3414880151882301410d885b16a23c440e580cf15d2401465c94592135086e48d8c05197a31044c68989148e0cd4828821b207235544aa421b83d208d410d8233044e41ac8028e691fc616ac0e6802d00f2))) (q (ReplayFast.packedGroup 6 0x51ca113c1411fc609ac023802f203a16941138e69288208a480290d920ca10ac8648994844f05047f1826b08ca08ac80291bf049a21ac8288827044e498c86c9064849b01542ea91bf086221a443787d90f4250ecb5782f91e5a0b74821422b842a50741d14141805e407430e8465028239a4a20900503e200bc80e861d0b4a190443b87d1036505062d284652826340203fc0290d0a014a017c63103a500a6029800b20ea00a401785c51cd20efc8358141200a07f421485d11cd2119423c90652c3e16a403f92628283014c014802f0b8a39a410a895d085100be7f18029001611941df906b0b56050480e802f200a07c41158ecb06f24e24a07422b88ca14a2017c0290a2a39a483a861f0456014c0058465043a023c1039051298a3b2c1ee83790f4643c48a2824d1e220a6c01794548a2b002c2328d010faa1e9c415837924c614520a0c3bf045605040144515a0ca11e476541419fc641ac005846526f605047658091006631b405a43bf80521a2c02943a381d23c42115c0290cb2002a102c1fb20a20b8c16b82051e59087e21891ac8343157c8764029a0ea41c430c8053001611940d0906b0ba2472c439887721e2212c86e821f005239a4115900507464074b3b9145188a19a478880970912017c2928eca874708a45c9825f0b92172c047907720ca07ec23b905105c63cb2115c0410452121c80e9145132900a610f9075001611948e5887b0f4e21dc86e886d24c6419401491bf200900a6029800b08ca085424390d9203a09ac7658097005202d210fd075001611948e5887b0f4e21dc3e8887321e21f640298fe31a0239a410f901d228a3c441bc8ecb045640140f8962e86f300cc86d422b843a017c292920b29ad087e0058465239621dc3e88fe31a0239a443688730fb2087c80281f116ba50c40cf84211e22419402f92be843f3f8c6808e6900a608742ce81d3223e3b2a0e9c261263d0686838907500a6002c23281d312be16fc1158ecb034239a45c9901d012e511c8028c450fd61e9c05a803520ca071e21e808c8343014c4af8ecb20ea002c232802906f208ac2df8619090e097c80281c7011e43640d085d7009607e48328f2d20a20fa42d782e505ae41dc102d04308ee1a7c2c341d3a0e241d4029800b08ca3f8c0e98e69040a3b2c019821f06f3407404b80b50f4643c48a294631e22450cb3b421f8016014c83a907103a639a41028ecb043e0394788421f846e017c68d920b255e0222102c2371fc616c42328205203a087c2d894d7084210f48328257a8a200ec41483fa843f3c448a290cd28a108166dd8261014a157c1bc41d39fc616c483a81d31d96087c1029004843f014c0f794170f9a1f64a219431053e3c441d1905c840b216c02941d38b6241d40298205203a087c802967700aa07bc2eb913303a5087e01685b1228625e2102c5b100161194102900503de505c3eb879b28a10816052805304c2002c10f808f04ae51d41029051061a0c2c8574053a072198483585c30a2a014c2ba800b12d640e4232847912ba41940f482190b5210ac80283bf0baa40742f98aab10d221ac3ec882703a600041fd46618cc2170e7f190390d7e41ac1018053001611942e146bf9fc640e4005857500a6145435f901d12d640e4390900503d6119423c803d20ca067c46187cd084259f495d8f108d7f014c35f90388e43176c48746bfa6f625aa28ac5150d3219860298575207251b4138896a8a2b014c81c800b08ca3f8c28a906b0406170e0788ecb0a5311e44d190648a2b3f8c81c87a5207241d402985750016119428a900503d603c4765847926f6419480e88c3084214a228ac2250ae90a3604b90f501690896112964680a740e44b5907100a641ac2d29039051a15d400584650a2a1f7480281f70baa03ac30b8f11203a099494f4515a0e241d430c8053207241ac2ba828d001611943d291cb10e6212c28a900503ee45a42518b828a2b010410c9254877f09948ab423190e6212c3334053851a069c2ba800b0b7e51b4118805304f21a5c2ed863109020fbca0496290b461afc8ec851523c60b8c38940538aea0a34029946c851b40e44b58fe320720efc835820320e216c40058465051a40142ea83e101d641d478885c3203a185e30e827f26d61f7a2e1c0c1253d0a367f19039077e41ac10190710aea002c95780630b86185c13a808f044203ac14687211e21189e0c395788c2f17943189157295648b40f345c38aea018c81c906b040616c4005846520ea51445c185d110ee108421580890fa221b48328221299217c482880372cd24d2479643bfa07225ac838903900163f8c2d88465077e40140f583e120ea03ac78885c3203a187413f864110e621dc87887d128c6000ca6445c380a64a7a1f0c1eb0b625144145887310ee1f643e8942b000253221dfd6cd0ae90a3681c83bf07c22eaa061c42d1185014e060800a802b01a468d400b802a0a3400580530b86030c7f1822912b9030e2e1826f00a600f4061868b20d602846df901d0d0216ac78890750916187c14e9089110621b430b81e92c6d185e2e88bbd0be64014210821d2c75170e02985c304e240e401e86168b87014c81c803d0b86185e06180a10f49170e0298fe3207200f413480b7203a185c83582030d321984210862720ca0fbc20885c311922d244cc90049693) (q (ReplayFast.packedGroup 6 0x142409087c12775455e28481212b6a4eea89ac47d26f611fa5f5cc5b25162faa864c58b0b2643221f1c34307c532562558c8c95e719dc57948fb992a483464248f991f223ec25684a515c6064457950d58c1a2fa2459c2f3116609d2199c33321a944ce0d681a7222d44be25691c6a24706b40d382ec8497092c8ea511f85d2526a888c1ad0b22069c2d086db05d943ee2ca82c727f143d6894853e973712d45cd4c17825e48b437990ed182d0bbe178912f05dd0c861648320a1db162c0e290e78ca652aa86cd45928ea1a4a86ac2a7205943461d694c09ab71fdc3c88d5a99d3115c039923f0bda33a40fe85971ff20f6c7fa50cda19a28f2674cce908ad433661c96b9168943268ef934f0c62189413a504b80ae412cb404e2190ae213c19a8e21247d38bea638e2e87b307d41ec4b0583e22c12369c3350da521fe19b887e92f31db44bc472f8b4a50ca338c72f0ce119b62d8866c94db087453650c184321e92148c479052142c604782b5175535c690c8d708d8b048c362431b863651d24d9c1ef136542be2898be298c34f346308456a1131294656460b86a61b3c30547e1871e0e445f341758eda1b9c1a987e122de1844acf86cf24c2292c3ab81749fdb0e3c1c88a0c8fc318443f04fd58d9e1c249a34b0b89823dca44ec1ab264a112a424c5471fd917be2a385ee8c071db41a386f30c062c2ca6e47e1868a1bcc3b69673232e3f5493086c10d9e24f48dd817525cd17beacd884884270ccc29085ef00f622743f08212906312c42a588309ff712b42558ca088071ab42014c17876a494460b4557841a07cc7a8436186c23fea201c5130805101e2ab8406a0fb13745334f8b832e3e2a7e5cfcb2d2141ee98490d50e2100a601580289bbb46646ee505f83e238b20bac1750b85047635a854b0f9204744244fd38a963f4a7b8d4dd285e1c82621c50f067624742c688af09c64ca243fc87f0662310a74cd27d1bd93a566fd8f7504123cca701cf711d3203b47014c559bfe315474a504ba53e4ea2821c07915c11b4e37186d29fef0cdc8ca40bb88ba02ec8b14ff39bf63dcc2178f749fa715340684dcf81d603c46e74e8381de3a0a7c7c87f13d937b62a58f8e9bc337846f64de3995212a46594de19bc607c46f04f2b80ee01ec52a498d8b5626346804e8181de03a47404ee7816e42a40b193be862747040ce431186220c4a76fc4e909ea501a6dfc4b90e4e0dc43ae426984d236fa717ca47066a31021b8c75706e138a671480f11c5d3ac62af953e9c5338a47424e2f81ca3bea714c0eb1d6136fe05291fe9b7b15846bfcd7f02d516a62d48d848aeb15d471f80ef1d61270624889c1083a4cfa436c19502d50936436824d1fdd36e62558b4a9aff05cc0a5819c87470e8c83d4d3d80d2061c97f437986f23f2471f8209206521ae3f7886b1c7d33065d48bac98db0a8430c81d890a316948df861d10a10f0e818842d07850f761ee8f6e988b538c9d991be80cb01840324827904e5b0a436c24d10da3f2223bd0dd08ed2fce70080ef1d2d2f2e2979110977b14bc96145318a624bca5d7c1ef1cd12e862608f2a87c70eac1f14b818a3602325aec017245a4242574d1a1279526960ca89a49557358c6ce82f91b2129b601e951e926b106c292490f921e24d482581ed1fb526660348524932b26544cc49a38d8246ea4ccd05f0862397a4cac42b085a39824bdc4a909562d6a49ac90f03f607c47e94879926a21e24bcc8eb211e4b9a49ac93503e207f470c496b8d5e2ac24a1d1c30a4924d67ed8e6103de3ffa41bc745106e1d84275956a921f3ffc7de82071fed23be25684a319bd21be0af862d0145176623785d890db07bc71f486b81d23bea2bac0f30ae90dc61b8894290cb1344971485ba50242c2414d2810325028e0b380a300a5209e4138ef904fe3bd2413c2831afd1fbe07980eb1bd11fae11e85e51e310f761ee8ee48fc7058c47747dd86ea1aa416a47a5808251823d0d41f10c91c8645283228d7f0304a3c466190960a5c33441d98bae47ba0bac72b0e52477c0ba81d9076d171627880528b8713a427585eb267d16a60788d228b0f02a4536457581e2375a294c0d90119145630c919c885307dc71243f3a1e258ba1ecc3d905161fba1eec0e71c010efe59184a516410e8e1f9828505063c3a1bcc3791c32083c7ed437984060804730424d926a08040f58e248457416c4bd8f9c840b17442eb8ffe8283186409ac5b12826538a03fc4210819014e0b3815f0a7d00a609a96228017067c830400580a600a4340802900a6002c232907100fe41ac2d281411d96001411582051cd2510480281fb20a212042e58b9305c62ba480e422b800a002c029802920e201fc83581410b4a11941028e69288208a402090050baa12042e58b93203a18743f186411e2221dc02f886d1c5e0222113cbdd203908160058053005241c403f906b028210a2002c07f20d600a40298fe3000a3b7c0f8928e800b002c029802920e201fc83581411d9600cc23292010f9a1f543ec87a7016a00140498f1101de39a47d1944100be4abc4db90052c16417493882fb20a105062d28465005e40740d1861d02823f8c135822703d240a486c907720ca0fa41158e69288240142ea8204845707a486c906503fa0844931900520a220942fa82e305ae1fcc796904306ca) (ReplayFast.packedGroup 6 0x2b321edc1fb1e8d0f3e92b86d2819b40941af900c800f03342b0939b0efe1c8c15980070cae21b43a141d38a8a150c06840cd856603340ca93bc819b0d44066419b89562cfa066c34f019903662558c8e819b1dd40cd80cd0566001c1948b79168e2a2c1a189f70a3e2ce496f87c723ce48545af80d916ee28a4255878716d1066e066862f06860d3c0cd89cd151229ec543935d2bda2a1425688570ab642bc53f419b869e0d0c0038329033605240e98b3516ea27cc1ce850f09ae042425985292b95074e1a781d30a5228a46bb41d38eea0d0c1a782b30f0e0f941c68d77029257b46328853269627a20cdcb29168a2d0caf688532a222c6207cc58b037a439a066c351019a03e40cd81d315fe29d467f83492329074e07c83db019a001c0e9819b15fa084e15988f883a7066c0f48a29193a29cc3b5898b23fa55fc63440f985661dd4aaa80cd03d2001c0e980f918d6133c61641d383d22ac42678ac081f3001c15980cd2aaa1dd41f280f9071a05240bd8f7d054e287207cc1e91876133c5fd40cd83a6066c3a58529019a03e457584ab15f503e63a581d3019a14a41e783db033607a41598213138a33ac4e18a4b093e1624679867725b61144abf8d7d23a6023407c4213842655fc33b84a509563382066c529079e0f6c0cd82b3000e0ca40668343149a151c28395d110ae213c8f3875f0f7a5ae48e89365156e238447184e325620424525840307d50336514967b24d61dac06280cd23fa4b6c66f4529879e0f6c15980070182167c32c955304f2292c8948bbe842712ac109419191ae0644533421398b2297c8ce8c1a82f704848e8908d02f5074e159878706861d2c0f4800706521dd41f2838d0426074c55f84cf155d074e0f48149148a296c03b8e0f03a614a46144a5b83d229c450d965f0a520a9c7958e46948b31947be82a71435084e3ba81e904261d7c03b8a45149a14a47074a4d83d22af42678aac948b01dc0f485072bda3df47078857054e512442791e719d22a823afc1e913a2274c267c1cb0ebd084e3ba83e5071a296c26e8a452cbe36a406884cf144a284c52681cb054e084a522c4dd24d6291460c4a5b82923194af68f7d10a60a9c06f92df14191e1e06095cb0cb20b8c13e474b86860acc00383290e96066c1ed83cf1be6296c060865904fa07143c34df383d235bc28495d110ae479c8668a292d722aca6b7ca3d145227523a5cd6f0eea4c743a54d6f8a8e35bc28495d110ae479c03b96b922c22aca6b7ca3d13aa287c371938f141d296e64d8a5b1599356e3b892ce8e971d2c5fb4caf95fa13746764a5b89ba322a4c5c12323f6327249dd2df1512492c4f0487590ea2af41cf8be690eb0e749b3486d85ca52aa3d9d02320891d2e0f48a3b0e962b323afc2a70ebe3fd23c3c97112e6292a3afc89328b25154806903f053a3bfa100ce95040237d41078f3c800f2f3400343d79e3607dc79040f987ae03e4b108a5a884b0e34acb4007884a001a3a5c07703a70a9c0658dfb03a63b82399d03b1ce203b476745419cfa39cc2608df287af03e470e81eb1c5903e672396211f9d008e90792b4800f001c4ab8540800f0e9c1a883430046157c003834f09661ccc01191a1069e0b5c2ad855f0a5e262c1eb80f92a5e1d7c0b384eb09ea09f433e8875286e3004220473387b60f5e3ba80f907c9008e1d383430045074eb1b95768047074c003834f06520d440118a8716462dd459a81210dc60e8495b87c710020c0c15c94b080470f5c1ed81d302a258941a8921b000e0d3c194872b296254bc3af80231406262c71a82d905b613ac27c84f109ea1b7401394032d1252ec381807100e61ccc57d8afd157a2ed457a4733824204fc3dc87ff0d921f0c1e841d3800e074c1a589df14e2137452e95d707b648b20e9c007069e074c1ebd21905b252c20e9c3d713e628644ef81d31455191e57e8ced09ba33fa259c787150d001e25980068a830654a7491f509ee13cc27691f7074a486c4169695016e21b2259c195195d001e1a1800686fb541c49d4007800e0544a5880f905b2500c1be83cd89562bb21bed173074e46545149174800f0d4400341d383960e8415380cb1fe2515477e4007800e03e61eb83cd02a21caca58837d1ade094c0e94007a36e001c1a780f914f61d2c2558b2e81f303e41e783db02a20ca4a5892b505b60b6427586dd28065a241f58413895631621f5d5ed1452215cb438aba81f3151c19494cd01f2466455f40f98a8e57b442b884f23ce01dc8e8916109c61f2455d4007869e46dc0a883590652470c1ed800701f22a241a48d7681f346dc28480f92ba107362558c1a81f3215c8f396b8800f048c284856307721b8c514935d2bda214c42b87ff109e479c8418705279a04fc084802b280600141c28733101e20343fb87b31ab651cc0888541060a12cc00380f915020734323841325ee0faa8e1c3a722e946fe25580d0a36f0544a5882d9280646dc2558a24a36f52c416d83a7065246fc1ed92b509d61b74b4487032ba2214c42b80df109e46dc51487c913b946fea5882d9243254d46b751b793c246b695b8a1aa33b142495b908d2495008e0118017001e007c24642019d2a080c1008e06a33301dc8b04ce5882e33923a5c74b2bad46562558cee87bf0f7c1c68c64a2cf380470687371c11123690d848ca2c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc41b581210a12001c4d293bb10a6215442b80df214a479c109913306660dc40f28349084a355c0cd4371800e45cc3b889a509a20dac9dd885301be14241098855214a44cc19981e900ee02348b091571c1e04241a4907b0a821b04159893d1136391c1068e7686671b9c28d86c32d8e1c4c3048fd524ba0cca1b5c8bd117e12945138975095a288a0ccc19929a10d861b8801f22e61dc42688007134a0d844f18af90a12048c840885723ce5ae40f28a8b07d610921b0c01f22e6001c3b889a509a20dc41b081e506920dac0e9876f25bd0dc600f8371024614248b98771000e269437395d110ae479cb5c81e507aa0fac2018425800e0abc0dc842329a204240b18139107e01cc0c8442380320044043867a880712b453f43eb8ee20f7e373919687ab1424ae8885723ce5ae40f2885301be261c95b834917e22c6403a84a717dd0dc63b884d1000e26941b08371095a275a1b8c9d10ee21b9c03a8371039627321b8c8b7116a1dc428d89752d8203748558ef686c31dc4373917306c20e7448484a511a2233c5318975095a29421b0d19706c10dae568834901b10d862568a3286672acc5ed894d019610949a342bb86921e12109cbe51576552461a41e5800e2b9a0c8d5ad1bba039c0768e8a803f0794aff801e820b03041f59402803f04140f2855b000e007c4e28c6719fe29c457d89c30576326c96f871d0f8a1f1c8be91e70236064467591bd0a9a127c35686c70db233cc39d86790c720acc3ba86968323046c63394032786053466b94d10a1a06e49258b74803f04140f282bb0322142400f84a519ee574c3de401f820a064428481e50576574442980df04260aec08d855b096a0ccc28495d110ae479c42a917d10a6037c2a3800721420dac47b8acf12761c7415781b929a222cc00c801f002244a412e836125d10dae28495d110a6037c4c395f52b2d0cce15d8333155e0e6c5674333930e4f920c8c10511b20acc25284ad0322295215dc11b000e42842ad84b502a252c439583a72a2a570cb1282cd0596280c12991bd2b32123436c93ef2a31084e47e8abe820b0794aff81e5020a084c55e84dd18ae046c9e18c4d0946574c62e4213820a079400382130576046c20182b30eea293454381b905e6534435680191f764a7215dc1e5020a084c00384dd0236180419982bb17ed0cceae18c1885770e7496f89530f8d084e00389df24d6030408d919328064f0c51d814d14a64b7ca6887c70372213c29089f2820b141c0f2855b096a001c08282130576238456088e30a8e574442a917d02360acc3ba952910ea2d8c559871d06660cf453d81b929a222cc00c801f002244a412e8361a1d61ca4029433395661c74550902d054e29ec0dc82eb29a222cc4dc8c5f22520dc41b042bb820a084c28381e50ab6001c514811b299a53a4ae5816b02de35c4436814304d60f7a109c1050a0e07942ad800713a628bc51495d1141a214c06f860d143e0e9ca8a8a6f2a6d04162838007020a0aec109877516c60e3439195d085770cd40038a290eea3e52082c50703ca001c15d89e313a2151c08d88752ba221548be82b30eea54a45b183331ade273438e81b911660baca688c5f00320044082823b0f0e021a15dca2910e9079615d800703ca1144538870315f633fc67c854b18ce001c61483a1256e1f143e3880b214a479c9258b75055e06e488b82b910ea100c64d90fb06d63c6412394670039079626782bb07aa07946348c63157a137462b80c10a961ad45f380cb080630dc38e860d0ed61f142118b3483cb0aec1ea81e50246001c201852913221f1c1f241e5866a1b8c091800703ca2c3c94e810900e601dc24c8a8687cb51bc1f2817e8c030e843a592b687ab0aec3818a7324d60f545354423a2fa22ac9bc43d59456277c30086b50962030409384dd0ace1b8c2a58a1901964adc3e287c7214a213c41795eb09861bf492781090bda108c4f986e112824fdc8d988c3037255dc1ea8ef08c03575cae58a191476042406595eb22e2584a1f5c6590a610aee2678703057633f42b5885301be0fac63595d915fd0fae15d870319fa15ac42b91e710aa429400383eb13c22bdc55f937d2d722a2415781b9222e180487d90ed1e3252e430988f88c034df447b800722221cac1d39515059a46cc129801d0c0223e6084904302710fae15d870319fa15ac42980df07d623e443a8349082523f686a8c3891f30aec3818cfd0ad6214c06f83eb000e261c43a8349056654a464a4499803a4fda1f5d1ad14590aee381800710ea28a415d8ac113c62be409183352102496c03b8a8b055e126215dc87514521c0c00395d110ae213c8f388f905762aec2c7810905661dd4a9490ed154252e40dc8a7b054e0faa15dd35d247e0aec22b48f990ea1c0cae88857109e28a400389d313ba163c35a8109249e27340dc8f9126f2030446bc4ab13b121d6003877515cd21b65608beb18751ef66778aff193e4a2c6164787896a184c289823d11fa4f1a3bfd11504b91d7e66e913506ed0b4e8438159004e0dec16991cc8e9726443e3474385e6040c17644998dc6215c9908e208897126427b841f0895126684f84990a7620a2391c99110ad167e28f92948a5321d4566887517ee0e8461b451fab4e507491a44cf800e114615990d08807001ca9543eb867a40b21f2cbf70196) (ReplayFast.packedGroup 6 0x479c90a8bb907022f542688765119a0faa1c0c91d07d6156c857434f940e0d3c0bd8bab02b62e94266833b07010d3e0bd8bab07de2a6a0f2c7a10be505ee0f28a07032a2a6c0ad8ba50772042c494892d09a2046c5ea84dd02f62f045cb840716d90796503834f125224b43b883512cb60f9c0f28a9a869f0e945ea415b940e0d3c1d3815b15360654825415ba2e62f541dc815b02160e920add17317aa13745e0855f074e1cac0a88929125a12d45cd815b1792128c5dc8b112786200c5cb434f97560fbc1a78a9a874b24a449683a50f122a6a1d2c4dd1782157c1d28ba502f62e5c1cec77507c505ee0a4850f066a0e7496f84d702f61f1c0848933011d0e9658a94cd179a48645cb83eb028a0424789434f869e246c5ea434f962a2e5c1d28145069e0fac2ad919307661e4a1d2c3b3125a0e945d58725162a2e5c371833502460544267837a874b0e940ca882d27450d3e09186e3066a1bdc25e87310d6a47c45da8503021201cc03b807907ea023c5dc84d91756042c1d2834f23ea48647c993a7218a468226cc99f099f0ae455a857687032f541c0890302890e065ea83a9140e2eac3ad8ba50702441426c438187522f542bb895517562e941c18391076a0e0481744cd899e13640a28bd50e3a0e0c28683eb1bda1334458450d89b22f541dc811889b3133c0a28383068e1db482844cf87de584454d43ef925224b41f784998c7605121f7ca0707de2c545d28177077224a449695012afa0cdc5ea8175011d0fbe5038b97065a12640a283ef108d1266494892d0c750fbe58a8b9702ee0ee40a283ef0932023c5cb876d03ca23ac33985772c2e07847e843ef95362eac1f7849997aa067402d43ef95362eac503832d230e2e9449482b58eda59cc475860b1345079637384d10eda281c1f783b906a24d6c15a810b03c90fbe5d58a0702421db40bb86cd028a06747d18383174a2c543be8b96870313441f5854b06a60a8c494892d16de45bc48d838d0d5a1cf45d242b7975613443b893f483cb46bc5dc4119825e2eac0a5855b096a046c095817302321ab446f90e521c641641f79131009213ac1c0871f03ca0ed439481452382008495d92d3004e101c0348947064e0d1416b808f056e0aac4f2935507060e444f38e3e8233046c5d5811911be439482c814b02560fbc08d855b02e601241c084b5226204bc38f83b5028a470424c93db1772128c5e441198236156c095812f17561b5c0a2838109322e944948a0706761bcc1da91c1004204645dc84cf1142133641084cc899f0cec958921523ce206c266d28d0aed046608c8bfd2241126608d814b0ab605cc09785472bda215442b917d109e479c8da89fd076a470438086dd06764ac4097807d011e48541a292c5173a1334aab89fe884f0fac24c8573032e1264213854f24d22a4a24cc511084e11449538cb7152a126c54b4451832e432a213c4271b522eaa226d4f30aed109e21385690aee53ccaa68b1513f5109e2728569084615a426e8511254e2e7a212c9fd0847540c2bb43eb87d62f3c211862f1755108e1f58bcf09ca1554502842317460e0c2128a99032e052c2b9816f245214340849165172910961f58bcf09ca108c5d18a05124a248cabe950117a20ca428c885888470fac5e78a0508062a6409084232b1a2e12211c3eb179e2814492892306520cec1968bd1260e2e52201c1970766412a1f5c4ab095a03445db84a5241a2f1a1f2c6cd02890f7e18f8b8887ab10d421d84fa86e3030432f436b86d619dc4b5436b8196033c579436183564dda199ce7703de401a15dcea308da3f72159cf6d041e37fa157c52d22d507963938f888337430c72941998b5e17620c0c31505d9007e03b8426800f563c003801e82bb166c864407d867a4ac48e84007800e551200fc62f003d01d64b9897127b6324200fc01f000e45cc3b889a5033601d44ac8abd12b628ac61b8be70c1a048406587c723ce0aec626807923f2042415990ed10b201f459a81b90846534203ec1e9054e02341998de480eb007c8b980070ee226940cd852909a201d457e8a7319f6049c28283e50f8e479c9258b7705760abc0dc8cd90846066203ad173000e1dc44d284d10dce057457a8aad11e223d44ef854b024601d456f807900fa2a1c0f282af0372182c21194d1021205940b18117107209cc4a786ad225217fc9fc8dbf1f9901d647a88f1155a1dc4373851b00ea25d4b608a8701ba2bbc19881cb019e3bca0aed173000e1dc44d2852909a2049c0ae83e50f8e479c400818103ca0aec1b082af0372108ca68810923f2334c282842486c31dc48b98007011a35d4485890d1646032c15990ed10b237bc199c0dd28aa19dcb2885c285771dc400383de83030cc492584d90a0a1f0c612407d83d20cc403e81cb011a388c449945928aa5b120aec1270ace45cc0038771134a14a42688a3b143229ac38e8149019612c42a58181218e1f1422690a522e61dc42688a6b1432001c4d282bb14a64e1c0f2833313e60abc0dc8423222e534451b82d502ca05749d6433383d201ec0e5808d1bde515471642bb9432235446987710dce146c03a89752d8227cc06e95ce8337007c8b98771000e26941b0819b145e2b0428482bb10d9066e003801f0ee226941b0819b07d612b455b419b8a8e066a109c4ab095a311a0cdc4d122e6)) (q (ReplayFast.packedGroup 6 0x23c0858a090a0e22e445d89cf027e27ec96f80df10a6029a09fc08f0216273c09f8bab02b62824514839c827f056c5048a29117222ec02d84988217042c04789cf02b6134422a83ea82170d1c0858bab07560ada085c08f0216056c26883eb2102217441086cd028a04e61c191dc82172c544fe408f82162c54047410b811e04e45d583a9027e236c46e810b0ab60d0c08d8b6d080e1b648de410b811e04e40858baa827f04fc0ad8509011e04e45d5922f028a574442980df075618341ef895712221dc42dd834b27e904fe0ad8509011e04e45d5922f028a574442980df07522a445be8121019605e40a1813f0217042c1ce413f811e04e45d583a91522246448b815b0b762e9c51494ca827304e40b6815b027e5604ac981450d9a24bc498863a827f04e40b683b9027e0c7c42e882102f62554546431f82b6142484095d1095a0fac0a28b09152505ee1e483c706760e0c1f28a9c827f023c09c816d027e58440a2413f8772056c284854707064c0c4aa813e82772c34ae84139827605b409c885301be04849a6817e82db05b41c995f082db04ec1c88a8d011e0e4409fc15b0a1258440a295d110aa45f41c185ef0d5a0ee42b489570c062e2448e811907d504ee0ad891712322a44256813b173a0ca419d8ba70a36216209dc08f0272215c8f3884f02b612b45ce83b91232245cb08814502760fac09f8ba70a363c5a09fc15b0a121f2435a90a709c61bfc1fa813f0bda552a09dc15b0ad2134408c8ba68273246448b815b0a12029e84095d107d615640a2408f814e04ec0b6808f02b615a40ce8bab12de0edc0bd8fa70ece0512047c16d0276029c5d5808f072e4912047c31f028a056c28495d10ad2029c0b6819d02a204ec5d5885723ce4e0c084816f0ab60fac9ae832d10ba20841ac813907920aac85a82b5011d0c7e0a883590272560a0cad6b3210105b60a580a7027605b40bd8145294a0c7c0ca89110c750c7e38f8561014e2eac09d815b0a1215a440d881f23ce47249c1908102120fac6de84b5226223a20bdcbab02b61424ae8964f10ba05ec5be82d590421dea0b6c14b014e2eac09d815b0a121cac1d99681267227241f5908110ae21748f38821270604240b6814526ba065448d8b88832b2eac4aa877a82db15843c995a2827704ec5c6891302da560c0a2416d814e2eac0ad85092ba2214c06f816d151e04845bd8399268105b609d8b8d1236029c09d8b8d2d02056c5d5850117320ecc28495d110ae479c427872b02a2580499c89c907d61ad43e486ff00fa4ac436e85ed011e456468287768277029c5d5815b0a1204ec0a295d1070621744108c8916f504ee0ad951b09562e4209cc1ad0356245c395837e814f04e41a7815b0276029c5c6816d07d6420442980df2a920c7a0b6c34f014e2e3409d8139074a056cac0839f063d029e09d8139032a056c284816d07d64ffc0a295d110a6037ca658143014e0c7a0b6c2d502b504ee09c8195069e056c284813b02da0fac16ad08126ba215ca86814482db04e40ad8509069e065409d816d05aa144c9a942d58ab604e40ad8509069e065409d8be310ae57b41d2416d82b614248f4962709da0514ae8935d10ae0fac2ad8be28277056c5478b8d23d20eb4b13812929a6051494995d10e3a1c1c42a82d52bfe45f435383eb0d6a37b47b3835d1f4904e60ca834902722a3c5cc89151226052c1d68d5b2cb104e61a4819502724a942ad8a9d125e24c41d6816c82730fac1a48195077204e4084813b0ee20d447ca83e7066242c209dc15b153a4ec42558bc28273056c840885723ce2154852854302460d240ca8509098a226409d813906520cc40478381153a0eb4a6143818d5a01cc1fa9107177610b45494349869e0d241c083eb02b613445d38987074b4ffc0a2438182b60f8c8404349869e056c5cc8b8d254a0fac840885301be55245bd4195869e0ee40ad8509032a042c1c083a5074e2e341a48b9125162dea1d3c15b06920e9c90f43e390a6037c96f92b716f90e9e0ad84ab02b62e7c4908bc3123e261c6a88144874b06541dc810b07024a9454e438182b628a454784ad15262c442558a94869f0ee40ad850907020d3c0ca810b151e156c5e69173028a2a74ae884ad10ae42bc549434f874a2f341a78144874b0e048b983a720962a721c0c3b90702042c2ad84b502a20e9c99d4381870204243c04381979a05140ad85092ba2215c8f39207065254ca1a7c15b0f0204242c794cd07d505ee4aa8b7c82b7056c3b9817a831722b448e417b82b615541a7817b0296065cb298573272205c40b784ed008a062c95d957282f70d3c0bd8bab02b615542728381074a2a7421386b506760f8c5479083113e453c22b807924422a4a1f1c4e5084e1ad49168a9107061c7448e8e9920a241dc458834505ca208404795e71fc50e061d2817b17560e0428086b1069d0e9647f815a8703056c9168381074a23fc5d343a5869e05ec5d5954d0aed0e060bd8bab02b6108c272434f82f62eac0ad84e5069e273c1c08b1508490e060ad817b17560d3c4e788ff02f62eac4fd844d14110d3e2aa84e508063e2c0cb89fd13f64f8c85983eb14121404b4f417b8c5e056e1c0817b1756056c5d2838f069e2e5a1c0c15b174a05ec5d58929125a18ec0a28383140e0d3c5cb832d02460f1440c881b22fa) (q (ReplayFast.packedGroup 6 0x88492943438686560a353c1ad0d4e0eaa42dd5db245521660b3886e8b6f07dc2db4721868a1c822ddc33b217105d615a81748b4702f42dd459b8b46166a294d21b0a511ef633a87bc908f320c26e8c7a907f2aa48c8483985522a9a2b6c56d04e520be0578372905b14bc76c48298ee6330a357cf8f0e8e1abc4f646fb853e0a6c70f46af90fe29222b6c68d02191446288896a8aa304ac01345118d5e521a05dc7731442154493480bb018205e409982b10f6e09f2099c0c102f2120205dd2a70a2e14442758ee3026657342b680c10df605e405d81050a72116c240804d26921edcb22827d021a1a4412e89811a0a0d5c8d482ec8d471a8c94147939ace35a439b8d628c8b14d429987930c8a36c2405ce691cfa1cdc73c460b80be09e226fc4df1cfe03c477044df81d658e21d4c3a90c16137a404c46921ad137e26f8de4837702f40dd827c90073ddc2348f72900303543e147c79bce03ac71e43a981d20ea21aad2a106aa021a3e2c1170226009a328c12b06ad1166162835688ab116432884548f87044c08b82788f7b10743de47bf89b20eac30386948f7b17ec96047a19bee37ec0f58df4849f43c43f982bd057e00242c1824e8f33028403480268f27371c29f460b81e6373a2edc5db0c151e26162808e8f0f0ae417747858fa25322150c55d052a0a847b24781869a440a3bec3e52b7a136a045c42101151dde0ff8e448eeb0344255849f19e11dc633f92bc8e7f1db426d44df81d603946e943a981e63a0a1b3cd6b06ce08247e343698de60c9a1b3c20f1ad505f61d480d0824b1db45804107820e009a053c71d114605241c9854709fe420439f8c230bde214c06f880909be45ec0be836706d2027c09280a68edf0ecc3a890f48c8716bc321476b8bd60eaa3adc2e905be054a317d17717c102fe0a580bf171d05fe1cc80cb02fe5a4a047c62f011d0d861b0808e85a70b4c04740f981f2023a082c105011d1d2e41f808e82bb05740474727a23e023a246c48d011d0bbe177808e8e4b43b404745d98bb2023a2ddc5bb011d02ee05d808e8a83150404746718ce2023a391d233011d14a6294808e8e43446404744e589ca023a37fd15d011d1bf6673808e8df7458c04746ef9ec2023a374d625011d1b0eaea808e803b007404744d989b2023a358d1a7011d19e6ae1808e8cbf1e64047465dab12023a32dd403011d0eb61d6808e8c9b1934047427184e2023a136c26d011d06ee0dd808e8387070c047426584ca023a135c26b011d09be137808e817b02f4047426784ce023a12fc25f011d098e131808e84c30984047425384a6023a12ac255011d02de05b808e837306e404746498c92023a158c2b1011d09f613e808e84ef09dc04746598cba023a0dec1bd011d195e32d808e8ca7194c04741c5838a023a139c273011d0946128808e8c9f3c2404741e58baa07921b8c371011d0c3e1ca830e8c97413437d90668c7713a427b84f522390fce3ec83f28c5f06e41a282ea82d305a4ab3460b8c620eaa1b0c95706c10b4e4ab82d28897255c225460992ae4f6a011c957004512364ab848c8c07255c301417592ae05d2300c957113917664ab8c168b87255c7b845bb92ae3b9a2d1c9571381166e4ab93dc8aef255c390457392ae5a522b8c95710b5159e4ab88288ab3255c7e6454192ae1ba2294c957239914864ab92048a1b255c849450392ae1bba280c957135113964ab8d548943255c25044db92ae292a26cc9571765135e4ab9280899f255c8ad44cd92ae59b2262c957105912664ab94fe88ab255c327444d92ae18ea213c9572cad10964ab94ea8847255c452440792ae4b92201c95727b10fbe4ab8b6e87d7255c8c2411592ae04521f3c95711350f964ab920e87c7255c8ef43df92ae43aa1e3c95721510ee64ab9086875b255c32543ab92ae168a013c957004d0ea657a84dd19f105664ab84f300ce056485f8026874f255c27d96950306428a05fc0b9017e0e821d2cd87231234fa1d0c957250241fa1cfc657011d0e76ac7808e872f1efc04743818de606a40d683b5025e0c9a1a8c72b2a110d3e0b1834886972f142b84349aaa6023a13ac275011d0d0e3929508863f539404742d58aaa065c9cf42b785aa21720bfc817103e037c8e484db02fd09ee29793aa84f3255c0d5932482f7048c19a8c608183030404741798cb2023a0b6d5d3011d056e0a594b2828b052c0cb92d0827f10ac73641398706322208cc279011d001e003808e821b09ec04740a78506518c8879632811f023c053410b8a0e269caf6408f811e042c4aa89f8814f023c45c810d028a042c5d580a702b604641f584ff2102215442b917d109e04e450486b5123a549c4fe8a7713f504e60ad811907d6420442e8821011e04340a2810b1756029c09c89fb027e0e0c48d89fc827f042c5d5808f228e27e209cc15b02320fac840885d1042023c45c810d028a042c5d580a714ee04e44fe4119811e04642688a088233156c047810d028a042c5d5815b0dee57b442e8821023227ec2809691079227f41c687932325046608580a702b615a408c410d814e023c45c94a50c75042e053808f117622e43c440a7814e2c54085810d011e2822086c13f014e042c047815b145205b45d5810d02f20e841ef4179811e27ea0b6c9fb29e60f7a09fc08f139d029e04789fd02b6) (ReplayFast.packedGroup 6 0x3fe65a8b69066e298207ec47d00520b8c17482dd0372066407380b1039e18e429b852b01fa03fc106820b03e619143c985e1070e07561118d1481ff03f407380b10372001c01482dd05d20b8c23e85370a6a12d427880ff169622e4132926500b20dfca458b3b1b6e0d7c6cc40ff81fa11f401482e305d20b740dc819901ce02c40e781d501e211fa07ec47d00520b8c17482dd0372066407380b1039e001c07f826500b2001c07f81d5196a092407e84691b2509262348dae83ab0f040b18d4e81ff07541e08daf1a4611bc07f41d58c7232d423485811a49073e0038d9d1b06367c6d38d8f0e6e03f402c82651a4211bc65a80ff85562da207ec0070a6e14d4123835f06fe31e45a38389054a590440640e7833200a416e82e905c610840d38535097212bc29587310e920eb413382710b9e01640d180e71b3a360c6cf8da71a06363c69083e90b661a7c1af8097006a0e24407880d0fee4374365886321e2093c16183fd0d72188c310824901fa03fc25f86e310860a0413f923081cf14d401482dd05d214ac3a481a709720eb40dc82e301ce13c42798323000e073c2fe86ae839f001c27884e70e2a1aba073c53500520ba42958749034e12e41d684ef09ce178415340b1833206e4003802905ba0ba417184b509e213cc0e78323016201641338db31b9636246d183c124ca522c106820b1b8e511c68940b189e213cc01482e305ba073c19182f5033206e41748421034e039c0588d9d1b4e368c6c7869f06be16a415f82c10ff236943f4814681cf362c6c38d851b0236242d9835f04e2093c68e8825006a11ac1fd40b180520b7427884f305c6073c19181b905d2012c27784e701ce36cc13882a7048e13c427983230a6e14cc25d85e1221202c42e183a481cf13c417a8007009612d427383c103aa36646cb827101ce1c546ca820d2915039e12384f109e60c8c29b85330976178488480b10b86039a0eac3c106be093c87f41cf833207140dc800700520b7417482e3034e14dc29a84b5039e01641bf81d504e236cc6e58d891b46365c1e0835f117e3f0463c8c2f1b8e17f417c948128b21e4a0e7c1990372001c01482dd05c6099c6d98d891b46365c1e08783039e359a3c1c4ef09ce51d4a2484468b5313bc273844700c643f20eac1a708fa00a417182e905ba06e40cc81d509de139ca3a82a681cf34240738d32874b34440738d36854f430422341d5800e13c427381d50e2a1abc27884e70e2a14d429b824706fe12d46ce8d831b4e36846c78d6106be07dc5a08b470d6a2d120eac2470232001c16082a71a42360c6cf8da71b1e35846d2809707d216cc34f861f10ce1fb40ea42a78b520a9c1d287831a310a9e29a8537048e0dfc6c08d5d06be0a9a3c1c5350a6e091c1bf83c1074a357c6b2835f08d631ba1d2c3c104fe07cc58d42a7965230bc19b8a1e8333071401482dd05d20b8c23e8421034e14dc29a84f109e614ac135825f04da01641bf874917ae066419180391b66368c6cb8d271ace0d7c17c8581186506662f08685290100e601c8daf0332348a01cc4f109e60c8c01c82a70e6e1dd40cc8d1f074a34623bacd931aca0e961af82f918750a9e6e281991a5100e669081991b3d00a615385370a5600a46c2826b02e500a60dc8007074a0b9401c82a705be14dc29a86550eea40a402c837f1b0634fc6c08d0717a60d7c51889eb06561ec401440398a6e14ac01c827102e500e629b852b00721e7c02c403988420e942e482a703721e0c02082df034e12ec0d1865520521f2c69f8d871b02362469880fb00720fa41af809b2c7a1f9c3c780510c6d1ec612787b08f0736bc6c28db304d62e4c2d78d2300b211bc697861d22250a9e1d28421034e22ec45e80590caa1f2c13882a71a8236bc69b8db3007216bc3c142a780b20b7c153835f01d634ca153c2a30372001c29a853705be0dfc17282a7078234d2153cb3b054e2fb245fc3c1041a2cea45ec5370a561e7e3ba8172874b13bc273844309320e946e286550eea01646c582711b9616bc6a280390842069c3e58d3b0f071e0c3f390dd08d20fea24cc26b0ca90e9632a847d096a12641d28d8701a209c42348d88893319543ba8059034e13bc27384991b5e09c46e185ad0e6e422c43990f10f0634e43e584428933195424c81a709de139c22187cb01d634da24cc6550eea01640d3827109321e7c260873711761f2c69687830fda1e6c23486428eeb11f4aaf44998caa11f40d3853304e2099445d87cb2132126231bc0b7004d126629a8533097212d4277852b09ce110424c86370d0615bc3ba48bb89de139c22148b988fe11bc45bcdc50e6e36ba23fcd230e6e34a20ccc097033111f6299852b08fa09c423f48b589562dda459c6b50ee922b610888f2880f101c1204155a10a055426b48ab80ca0212452c04b008e05aa1b1c5b11e9a3e7c1b18ee4914729b4a8f804102191c1621382d48b4f4924817417b82460f2485d88171036207c3ff884f23ce472418187052ba2169c0bd489d8a125accaca4455960e564422a489b871e249a1aac05f06a9224e06e951290ff06f411f459ba2da14e43b686772356124476f859a90eb57b48cd830e90df054c01347819902439464b42a183920a8207cc2b101f1096612c82748bff17fc3c0479983521e622edc1ab0bb519c6324867090db)))) (q (q (ReplayFast.packedGroup 6 0x40d40788ec701d63c340798e631f3a189c82d805f007a002c43681af25765a2c8008fdd084208e41438b0520cd002e07b90351f3a03c476380eb1e1a03cc731800b20da36cca73816702be18b40b1842f01fa017c01e848f0cea014c97f840302a6010c35492bb2d1609d41d582190cad03de005906d0d0e41c2005c00b03623b1c14e80f101de40d4731822901ed06c6005826b206a06c4005804703a2398c112c1b924a90746005826b01e640d20d8c0eb1e1903de02092548087014c84783750b45002e14e8fdd0cc60c04731805f001603dc0d8944504661d247949067006e16ac2e892770fae21342f9842108560224021906083630a741808e63001609f4b45871b053a0c04731800b206a09f40d88fdd20ce00f414592bb08422c120d8c2392d1503de7ee80f7206a080c0f59067044a400207bc1e91fba1d2483381f1200251542ce830d06165a2c086808d002a3394b04400b853a3f74826800b03fe081c0f6903520ce450c800400ba09a3f740058f29006e03dc0e881b10602398c14e822520023f743e687d9227608aa0e8cfdd00163ca401b829d0602398c02f90670b56174493b87d7109a17cc210842b257e418207bcfdd00163ca401b829d0602398c086803d01ee419c2d585d124ee1f5c42685f308424aea07bc64b0f9a06c2005d04d053a0c04731805f1fba00fc2f8906706821f3407b8275046e022421e800a81ef0c04731803f053a017c1128279200203dc081904105f2187c81a81d10fb61dac3fa857c8c3f017c01f823701090d062f890670602398c14e87d9044a400401f904d053a187c17090410682495411b90348c9743c43ec829d203209d48a1962f2001187e02f91230e8619a22f8cfdd0bda16ac2e8876b0fae21342f885f30c96187c837476b83663f72334c27901fa043230fc42108564d2483041b183623f72180cfdd0602419c2d58b7e860303cc3a49034853b3c3414e80eb20690a76786876b04c240648a287ed102a0a7430f87831cc6122c5d690670cd20c042eb90008f0701cc78680e91cc51dd621093488ed73c340728ec68ebb43cc97183e922411d2634790708e37088480045a98f3204ac976434b89e216a20b0c16102c60d2a15fc97b057e12b45b2471784c226ba14dc29f0536199430c8fe88cd72fd46018c27142e2f94b278c248a5707f40f88de1052a384a0eac1d50cd50d9e1b3852a8d970ac4122466b9f7219ac7758e168cd70824335446f9caa39442378dd48c8b558497140fd807a028407e4643853a45142458ba90afd18a666091448c4b04bc83f45db8d361a5c37785da8c4718c401142c9868e0fac16482ec87d313ac97e4115863e04541f44621a87a44da30bc1a7038a136a09fc13f1cd610c483c413f885a04fa1b1cf9d1e723c9c1b145c384ba42449c545b383e22dca2d4c4ef09721daa0eacfb9040e07522c0d0d3236914ae72993431c2d131600a823e897f0c249a74369876a0da2257c3e50ec512663798322890f00d42d7846f21d10da6097836885270a4c4d6401d837200741224485a69e580213bc0a9014209da23fc42306d111f61c6934f127d11ee139914b04f910be0d381ab04e90ff6a7c853e87f7425c3ae83f98c4a0f920acc1590202480a0acc72b0766480c0ac94d287d305ac0b793a1078d0eb63b48832874b155438d432b8eda4532173c5610e910b060b3862908f6028a15fcb5b09562d5a153ceed01ca3a82140c6e121f1093e38b82e70e1d09260fe8f2e84473a9c76485151d8d08567fd948c83f736e45a841d583f6084470841cf84b218c4312827483331c140a240aba9f602ac84d417bad020ecc2628155017a05aa09ec11b0cb503f602f802680b30cec283839502f500e613584b500521edc01c826d0a6614ac24280d10b0234942348d26807309b401c82dd093100e601c826b01fa097c02c40fd9b66365c69384b500521edc6e185330a56121429b8535048e0d7c1bf8dcd0b0231ec215868f1b8d00e6299852b096a00a43db826b090a14dc29a8039042a121c02c837f0caa0ba43a4813d012e066445180fc833318746d78d93116e43da07ec21505d2001c243805901fa00d423781cf1b3a344407f8db701fa00a435a8dbb0d1e13c427387151b6210bc663413d896a00a43db813c8073066424c85330a5612d401487b704d6121429b853504be01641bf82e90e9200e409ecd251a46347c23f835f027900e629a853704be0dfc02c84f109e603f419185330a5612d401487b7090a1d2401c81d51b5e1dd46cf41d589e213cc191803508de073c5558c5a807314d429b825f06fe12d401487b701fa016429587490072075421688b683331264299852b096a00a43db826b090a14d4174874901fa08a40cc82e9096a00a43db85370a6a001c12f805906fe00e41fc83f70446073c68f847f06be323a111c4f109e60c8c0148d9d1b22358c17c8b2f187e0cdc8eb41cf812e436c3d187a921e21e6cb1e864306be1cdc6cc419985d212d401487b71a4a36bc6e28d9f0e6e001c23680fe81fb09ac29b852b2849039e29b852b02e102c62d285d50c2d00a625a802925c605e429584b500524b8c29980c1090500a629b853508fa00a417182e905ba001c0dc819901ce02c40e780fd1b0e36146c0968d01fe11bc68e826500b20dfc1af8c79168e0e24195824f1019) (ReplayFast.packedGroup 6 0x54c01781c9010e008c00590391e22014c1448677077d00be0e48087001607441118f1100a641ac2ea80e51d9600bc113422383a20724043802302a6002c34381d90baa08a41158f0f01ca088c1308bdd203508ae30c8515282a3a141308ef9052e2c8c2568b0484533bbc28a8fde826b04d40e882310d0e074404381d903e23bbc7ef864301ca3f0c1308ea283b33c2c83480e50c863b14130901683a3021c347868520ea3c440728643060104d604481350d0602240e48087001607447e48891206e16c402b846508d2500481841d183d603ac7774135a47240e2044d3eb206607ac7ed40878046022409a81c90456074413e827504ee021c12641d1811204d411581c90046002c003823500be08a424481d10eda1a3c0ec890f021a05544de92bd06ad07460e48fe320ea59bc0e8944511063cb43e8885e846b072443c868f175e3f8a115c1c90cee08ac3438685046308d47f141358112008c09a8677283a4014343822b84fa539c12641358112008c09a827d04ea09dc043824d2c8e0de209ac0890046002c09a81d9021a05541188fbd20063a9c30c803308da201a0ecc68f2d1609e443c4089804601b41158089026a1a3c0ec968b04f23ef48018fff1c4a10c44c642798142515488495ef1332503411bc53925790766005810d02aa0764118d455257a57720eccfbd200609e47534135a00a515403496d125fe26f40864089811208ac036800b06821a3c15d82370c3201440ec8297026a38647ed8fc30862098411841358c32076414b81351c66098414e41358c32538c09a87cd1096127c0e843419fc641d4734861923e65054180d01d04c23b2a11bc089045601b400582370a4a098424482bb03a2220c44087910fca58bc7e19017188a38ca15dcfdf20d231147324237811208ac036800b021a346c2448233046e1f34425829d03a2311483441d18c32074214ece651bae09e630c9414846f16c490094171bad08ce38b8e1884630aec5c1408980be001c01181532d16043468d8089107a14b487e8d7e8113022495782be845701b4011800b0cee1a1c342941d1fc641ac8028c451cd208a6a73805f1a3604320e8c5d70cc90556395908e810f10bca73957729ae1a544b68605010d01b60a9827d04ea008c005968b03a201b4a0e815480db01b4a2a95dd0a3e423c95e406d800e01b48018fef051e3ff44da8f4c83a309f4011968b02a6001c13a8247001607240e885b102aa25e411490371c7e26cc17a83570d5e197a114c5b101e63994145805703cf12ac591415584fa001c13a842f004619dc0e780dd0a4a1cac4cf891b0766003422c8155252a1abc0608d9d10b107467e480f31c31067e30c81d080db09348018fbd1c4a1864a7181350f9a212c24f857e80af18642eb82310c81000633380010f0a220a029d0751e22145480240238456054c03682b1085e09d4052800700ae073c3958023037603041ce8151015e27240b48053024a067c6d6819d1dca3e8428888b31e6d014e395875500a5067e158822b04ea015c0e7806d018202bc395819f00a736ec0298fa2833f0ac402b81cf085e1014341819f0b9a0b8416d87890fd5067e20282cd237505a61d98566804719bc06e816907661a0c303802280af0ac402b869482d3539c262405780ae08ac1588275085e01b40f4800b0c26109406080af2d62067c6da8fdf20e6418c0b4846917420ffa0cfc22b0c260ac406096b100da09d4057842f084a07a4005819f08d236bc0298f98833f18640cf8fe11ab23f642d6816928a23c9423b8876833f16c432088770fa253240cf8f271b5e05a2043c25d07ca476a02bc2b100ae1db449b405780da0ac413a822b018202bc1ce80a5010e052c02b825d0c6608a202bc72b23b6171402b408780da0ac413a822b018202bc1ce81bb014a10bc00580dd010e0974395815113920b1c6d681e709721efa0f3c72b00da0ac413a822b018202bcad380dd03d2014c0b483632a2e0f72043c00703d218cc129859908fa12d44e48053078e01447728f9f1f2e31b41db81d71e9901b615881e70cee09d4119806d260213d424b406d8456079c0438275085e19dc03684f50de21bb43a996191eba0eaa036c677092e19dc119836d06de56e427484f709de107420f806d0cf608fc303849506c214b488585a3244d08ce33b91290929021e01e86772202125c20f808683cf08ac0a980a1056210bc13a81e7046655dc07e82cb133d08ceadc82370562446c119823e846f1caca0283b32bb908ce338872b000e028433b85fb0c0e0f941d591db0ec657941b7836d0a5a442c0ce922683cf0ac413a822b014219dc89495e5056209d4b048593211e03e433b80d5257a079c33b80d512da0ac40f4800b037605b42068087046603cc1e18fc8846739947128e191c7e397c23483e084570ac413e4229939216620e8c28b03b106be357888c82a732dc8dc87731052054c06e8f371e21054e0a98773105232dc0d781d1019656ea0e8c56909ba02ec0d88a13196e02ec25195db10b6314c4c08c86836315a426e855524d202ec60441af82a615549348773105220fc0d782b1107240e20d7c829196e02ec25184a915c9054e2aa9269105232dc00380bb0ad2054c0d784dd093e2b5a0d7c0070aaa49a48dc80bb1bc5054e65684a3194103de2a983ac808706e4a0e400b81ee)) (q (ReplayFast.packedGroup 6 0xe0c0008adf029245546074001800e329c1a08cd90706052c0bb899b02b204ac92f835719ae000413b83638a5e1ba4304435782b2266c1aac3b5068e0fba0accc4d000e294c0918ca7065a0e3c1a08cd907063c1c0ac88191036335c8be91e709a2334c9c395e11f02463c356810909822d6c1a990490f6e0bca1a0c99b08990c0e05e8636854b0114570812723720a92022c04504ee054c56f42a5894a2b7a13bc045024e09dc15283030706052c92f80010a5e0d541da84a514a60cec6078391208e39741a28d748607049c58a84a5190100068a992bd0ee21a1c00042a5894a313213bc15314a60564640818b933e0ae409186e3065e2ad46074159800e294c091850f0dc60cbc17a86f707060e3cb4885bb1f02205c35681090ffe1e1c1814153894a049a022c15304ee0cec0228add0d6a056455b86e30b1a1ff455341598a962c5455391831589011616a8109028a01140cb855524520a9462589512bd6056441d818b18610a9616a8109028a01140cb833b272e15549c689970e0a05641c68c7f07063e0213bd39714a2275c35a82d5032e0424af590a52452225ca938a2282a7054c0a8872b1392046c0a8854f074a47940b784730fc5054e2288ac50706054a093c127199a09dc8dc8cce84ef001c527827715b6328caa68c0a84ef049c4148ccc824f0d0413b8cd1054a31f4093891b15b509de0038ccf0a0e33441528c7d1946151cae8885510ae429442791e704ee332c35a810b1892293c03e872116b109de66882a518fa049c56d814b132604f413b42a5800e328c527959510ba208409c8c0a824f001c651812718fa0d04668964b054a333a1a0c9930899049e0038ca306863344b258127199d0a9652782a523723332152c0071946471406f885321020d02093c0070e5605dc4c98ca32ab604946058c4902ea293c1c68127054a2d621a0c4d119950c660a592bd297a497a093c1270a120cb4a3e4313800e0c4a18bc391205d0c4e4cf84590b3d0c467bd8b0b1e390c0601e804104f9080e0448fef04063ef217dc3eb0e210a762af81728527052c2b34107878e041a144c00716322c9c1c18b1a850f001c20a84ab21110a0e3b286730cde0faa13cc72b0dce15040924235800e48ea115c22b1672240422642338e3e193a115c00704562cd44f48555237249a43b983570d5e2cb4046921084572c5c1198a7b045627a4aca885301be54b2119c233046a246c59442338466001c59b814b16560e0c59486af2bda0a0c42b884f04f10a0e33c813d0212163c599427987662cdc4808b2f04ee2ccc3e486dd260219dc24e8b3084ef267c165968104a20ecc395814b096a156c1fe86e90cee1824225424d800e0d5a119c00716561d1c0038b372bda21744108b2b04660f2a11ac00702962cac1c1871d046a2cdc58186ad0d6a2ccc2ad811b09aa0d5c0b982f30b960304b534235800e134459984ff165608d41199562846b001c5958391162d08ce1548b168457001c5958399162d08a682a83b30c465a02113c007076d088e297853d02e107f606085310d85076639583fa838313c41928a36837f06fc0e088c925c6046c1ef41d1a0722e2c765419f88ba561202cc6e300b1058616a814508ea05820a7c14f284104d694a94d0819f06b417840a3871a0ddc49f405382961b0a017c35d05f60a4a011d46b0709000601181b90001008e00386770cde0004011876d1b7640e401780531e22028c3ab8616805f1db481c8673034e033c83585bf0c1e1cfc0469039033e39a42fa820b20a1008e33b8023026a5074017819f833e0744107842883a307440fa90050d063ffa0e8ce690d0639820cfd0391fde38fc341887c826b008c339800102a62bc43418755026a40cc0cf8fef03fa38fc02096a906263dba0cfc673070e21aa09ac13503ee21ac07583871de904d60758f0a819f083c0fb8e69070e4012011c67702a6008c81c80531e2204d4591839d019e113c0d7413585120a0c802901d21b22d74a1e40a381c63b2c7d180c10145014e0a990390cee0004a0e80dd005e40147348c1f0cee069c26d905d0b7e172c143906b20ca2c84591849d0dbd008e33b86730002054c3aa8023283a00bc029825b077e389c07980878b4e3fba029c575005f017ca738d1b0231008e714886b04b60e1c41383be8003002c0438001000a21ac347868700463bbc7ef864304663f0a011c1d9004639946f486431c6609840728dd68047082468087d7109a03a478784310e5d0006011800100a600bc3b69005026a51242ce955b04b1014e3b390cf200a1bcc0318620805f008c0298063033e50f401740538002021c77a8053200a1a1c80186431fce09840728ea6833f5124a2586f30b1216542f4819f1a0a14bc29a81d11ae60c4418b82ed08a61b6a0e8c06321fa5a641639236833f018c18c830d062a0bac17693fb22421b6a09ad005288251240318837061a3852029c0eb1fdd00bea24859d2b4e0962000c0870046054c0058135005e10bc13e8275007a029400380530ece1db40e88229000214546da903705122c8c58d8b27164a592c7cf8a7902be059c26b876f238100067878efb0c32175c0cf828b000107463b6876702a609f40038275014a10bc04380230cde19dc0e7874f02a205a406084b3019e34dc0518ee4819f0dac5528f372c9629e40678a8280a7) (q (ReplayFast.packedGroup 6 0x3adc1af93f30a9500be02a826b1d8a09b476982dd05ae3afc0fc802f1d9a26dc0b542bd8fd220443f387f71d8a0e2439b8ed705be0b941748eb71d7e3a3407d82bc8a9f3b141ae854b9d9a26dc74d42bd85f20af2040c0810001150613684808507045c01e816a82a7524c14181528a5312d40a5872b2d02272431a852709d618f41f245278e564c048cf867710b114860dc95428a3f0484284833728f9105e20b800084ab170c12a960881ef089c07b45158a2e0002288d2210001141e2d6873726be18fa280c1a9001a005c034856687f3042415c82ee81ef03dc96c85c10ed2485c1fc917886c70f040f98362852b0a54a3144d586b2096210ac2dd06ed001e0038214898b001c33541af800e06ba051c007014511f6003847c81ff001c07f41fb800e07ea260c0070d5d12e60038650893b001c6bf42ef800e0bba0bac00702e912560038e2e891f001c49f4477800e490a23ac0070a4d11ce0038b5088b3001c4824453800e2622228c0071695113e0038cac889b001c56a444b800e32ca214c007187d10960038cb0883f001c4be441d800e2d3220ac00718e110360038cb8880f001c6394403800e32ea1ffc007197d0fee0038cb487df001c5a743dd800e2d4a1e1c00716a90efe0038a42876f001c52343ad800e31da1d2c00716750e660038c2e8727001c6374387800e28c21bcc00718e90dbe003896086d7001c5f64369800e2ffa1b1c00716350d5e0038c028687001c6024341800e2b6219ac00715850cbe0038cbc861f001c63c42d5800e310215bc02700d20fc2124d3fd04120922152c17901760304298810d13762e3c8948229033b001c0ce42778a362f62014c4b500521eda08ac55b0229086e0dc834505e504c63aa81308363111400040cf8b22069c2d086db019d065e7d8842b1f5105860ab83af2349054e24d8000824f4a5416b8368824b0ac40dc84d904e9029e1da812f05620d140dc82450642140202cc2a9061d011619d921c802b001c6034001802a01644b281b100b200545f7801500b228cc053882900020584aca885d104225940228c8306aa1e2c6184045802a01640538829000205844b2814b008a09dc33b818b1862497c95e812b06c5016602c871d02c20e0c05388290002049c50885092c9e212435681251822180c5ef412580b2029c414800102c2049c508959510aa45f438e83830a122124356964f024a052c02282771bda30345ef855b0236237c92f812b02e60124304412782c20aa409381610722016405388290002151cab1873d09fa13fc356968914a1049e0b0839100b20e0c05388290002151c28482a92605049602c80a7105200040b08381118e593c4a84059873a05840538a571342304c1c8805918a20ed4154812507920ca419d83ef19b5049605388290002052c40f91c9210212ac66a813d199101660b082a914ae058419680a7105200041e48059103e336c8e48196814f0114053839d15c5029e02289d7002a2b140b08383054a32dc00085092c9e17bc55b86ad0c062b8402289d702c20a9465b80012b2a21744108015158a0cec9468aa6808b0e740a9804500020584092964b014d04960228153024a05840008a57094a564c093859b19b5054e00a89651466054c0d8c44d1909054e0038121008a0004284801512ca05840bb964b2b2a320c42b817523ce463c59e40a782c20e4c02280010706560452a84d1014e2942092c161072600044d09581118d01168dc80bb0ad200544238cb7024e46e405d856902ee05844738045093e331cabe821a808b32dc09380bb093e332200ac161002a06c4022812502a62b82092c1b1000204940b08343056e565442980df05a206c40b0804502a6304215bc161008a054c66d41b1836246e416a41b181760d0c00a812503620adc66441b182c20cec65b82a52a8206c216ac0bb198e0ade65b849f024d049600a81250ad246e405d821a824b0584022815314a900561d9872b243606640b08015008a049452a401582c2486c0cc800105aa0114092839d19b600541549595056e313a16ac161008a049460842d1873254b20cbc4d1210233520b0c00702c200040cb816d1ff5084e0608179037209f20cbc00702c244bc0004161a372001c05d8ca102c22b4c5208527195105868dc8007032e432c6528ca905aa04245208555245230f419a938d19560eb438f81612249054e0a9800082b318441a981b90d95054e395916d02a5011637b835906860d040228a57002a31443fe8c12802b0ecc4cf968106a21cac0a886f324be4af4adc909d05a20c4c29080150ce614a4b03887e808b0d040ac800106b20114adc867723b613ac27a86dd23da084caf68857109e0cbc08587c90d5a5a2452887fd18190d061a1815900022b8c02295b9156e2a9c0c5c2a910e9056600081772c960d0c0ac8c51076256e484e889318250566b2594f31825000600380011902062c56f815919ae054426e8cc5033a1b0a0c5c0011902062c1a18cd88317001c0008c8102ee056466b8ca714a60114adc818b189905660038c0f194e00046408b15189a0e542688cd30dce1cac0a8899b0552056456f83b323b65a044cf96010c620b345299387065a048c2ef80731aea06e41a9840682b3001c6538c0f0002320458a8c4d05524adc06f88170ef6294a000c001073a3362000c007194e) (ReplayFast.packedGroup 6 0x56542848123065a1f0215ec3330412417a15dc3ed170d0966339866f07d6180a0aec15d04b1039615d8dd901ca37aa15dc0e901de3a1a157cdfb01de3a4214fcebd085a375214dc42b086238da148c44500020a4421584311c850a4622280011c8a10b481e428da4460bba145c673076a04bc39285d923760f8c33f832125560b940e7426994d2016c533421f806a11ac146420594e60e0c51d42039c9640940768eb883c3071413e41df98d233fc53983cf2705068e110870a8313059c395905515460ecc8cf4181839e1a4a0adc14b0cb5051690d82d2827f0d9c4568d6b0eee386a098c1e1061a0602073c13f036102c6097912d049902b646280008157150c94440a38f8a0f7a046cf6f1c02083c7cd406d888e0002030c5a50b6d00ae015802f10d615d402480a100c2069c03690f325c64f442899565234501b62ba827100161194132806d01e640cc7f78851201501b671f8e251cc202c47194061805621ac2ba823f00aa01b2015c6870d1a1dcc00580a308420234158800b01d203bc01590031ffe3d347538ef5040a1cbc5c18261136e21a4255849f1ffa212c14d8b22805703bc0158ec904d60aea015c0ef00c200ac7ed8ec5005a532413087cd07e6405a030cc4517060184255829f1645028e158800108420afc25684a30182157c5838b6a811b38947308e650e5e2e0c434846d07e6375c1308e3280c303a40778061011a2fcc4db8e84811b169413582610576087c7e140619d8609ac7eb40519c0237e45058e0d1c12008e30e8506800f05ac003803f24aa137a003c00718aa2c741a4816b05c61d2c0a8929104f20932003c02300a205ac194808d163a089c23b80070b0e57743a582dd0645008e073816b0652023458e806106b202ac1b687c300d2028c13e82e9015a03b474b8e931d1e3a7c1e082f90d3e008a056cdf722ce07cc44583c28147099c051405186520144051827c80a302b419480ab02d6039c1118161098202341b6813102962e3c02882e9038a1b941b085f717e6165c1e081fa815b0ca40988b1d011a0624073815b000e02b40768e971d3a3a3c1e083d8800f0ca40034131963a04c40b540e79bf60ca40468b1d01ce05147a381f901560db47b582f9076208aa055c16b04e60b74055414582d601a40ef87c3062a02aa073c16b06522c74073813180d21f0c003c0070231039e0b58b1d0e960b747b583291bf6045c046806106923d1c07382f903f208ac0a2824b275e04c4a3d83a4828b02a4a1396970289056e58e8dfb1c0237dc1b1828b04fe382ca138df8828b089c23b857681cf3dbc7a381f90511001e0b580a305ba0ba408b811b044601441a481792a1e039c37386e5000e499426c80010bee00bc62a83c11fe5039e0b580a305ba0ba4073811b011a2c740288349055e051428e8c5509824aac31d84d90dea503427d818901b905160b5811b022e05e4a8780a305ba0ba41a481450d56547426c414589d613d422140ab905a4f2a051c16b022e023458e8061069209cc05487c300d242f41b682ed0b82028c351857709823152051c273163a42f41a48278811b31541dd8b1d00a20d240b5811b01460464139817905ba4b8c00384c10c4a0c74046941d0f8a0c7c297934e800f567400340a382d6045c08d83bb163a01840288109069202a43e183a100d2023416e827d0c2a0f0c23983ef0b1e194c39f83dc811b2c740348ae9015501861a4816b292252cc0ad853d00c2229417482dd078e0b9c13382e3011a2c7403480670932089c0518e02811b018445294b306920f1c02f84de80c352cc29e85370ac2524423d4051a5a214dc0a885550a7a11ec96881510a6e05141a4816b114a0b741e382e3011a014462a8b1d2bba01ac033806109f611dc055ce03063a123a046d27b0a2e0232028c16b114a4b441718349078e054416e8537028a315458e806b00ce01a4030805109f5018628c953d0981014623b80511c050156344826f12ba19fc101806101764964b1b808d04d2018c02a4061834602ac030808c8157006c92c4061815600f40af968b24b258dc0ce841b00c2159c22084790b721d4c1ea40ab807a19fc0af84e72d164964b1b808d033a426c00d85670ea20b0202ac055105202acabb83a3163e127c590420384060a4415e87ef0892460449a4291840609bc6c28291040621ac1f4918112850af610182918a2610440174203852200ba0d1c26f1ede068c0798e0083873e7c1f98f4c834700f41378f6f01d6495477240898b5e11a4889897680ab02241018ffe80a30b74171831d014500be2228995000100ae135802f00563aa2017c1c304be09ac756826d1da618740178ddb00a20af444392551d110146135825f1d5a09b4769861d1d8a0d7c75b82df1dae1cdc2d6908b10e643c4443854f1d1100ae135825f1d5a09b4769861d1d8a069c02a8eb706be141c0158ed70fce0ba4430963d0122032474480692bde070c437402b8fee068c30e8ec50a0e3b5c1748e8d01f621c416182f50b0a5124a2a81df1bb63a24028802b01361e3a02ac26b1d8a097c756826d1da60b7c76b87370b5a0154766835d0712204c3cd908a80ab44f418a85e528aa3b54a2e8e88805f09ac762825f1d5a09b4769802f0fda0af43cd835f1d6e0b7c76b87370b5a422a017c26b04be3ab41368ed30c3a3b144438e89005e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f40a1818106760114559823310520034022814b0cb60692119c10923e2046c61a413d8286011461c801f196e324c085c4a30885011609e800d008a042c6468cb70886126c649413d808a042c64a4045828606041ce8293001a0114b25813c808b0114149800d021608ca1b5c41723d504d6296853b02690a4e085804502860a4c14ecac7196e2b2424d84428527060423a83870301042e08580bb001905de0bc8bca8217050c0c08509008a042cae8885301be05dc14e8ace82ef050cb258379020904f6aa68bfa821712b4252839d11f501160228381076a0664006816d2bf606040a18381076a06640068509008a042c0b6814b0cb60424ab895d110ae479c4278547067652649b28edd26fe1be4039813d014e05da022c04507020ed40cc800d24be052c09581950a5e1ba430484a5190d05de0a18181168e2d145a086b50e0101161c083b5033201120a1c143073a0c3a0a1c3ad086210fc0068143066a052c91481770212058c2c78441080d05de0a183350296196c1c983ad087e01120a1c3ad086210fc00695ed10aa429442980df14520a4c0a18677094a10520a1c181024205dc0a1816f0a5e0dac23e93408287050c29e8c65071a4d3a218c399075a10c421e800c88630eb4256839d061e0604221800d26ba10c42ad8406888715543b985108863060428795d126ba215c21884068883156c08d8172887f15a421ec82901760cd426e839288170c8cb4443d58a2a49ea1c3d54d17e10de60c0833b021247c408d8aca853b0b445fc4293821257ac08d840684b30b9c1d8834724c108ce2558ac683cb0ec421b418184b228f41c38181046628d4006839d147e0794b25815b13a909661198a35070e060400f8a1f1182096435894928467060402241e583020034084811b0b1e28e20cac6f3076a4d3c682828a830315a441480bb13aa28d426e91b9147904d60ce816e824f0304240410ba4be052c38f82330cb64af4a1382e906e103660a5819c808b12ac006401f801a007c06c810b008a28f2085c0d9003e00342688547021627ac4c78a0e82171db451c800d056245bc308835503721ab417381810c5e05e497740d9803e0034aca82bf10ba01cc03b88210f1603640ac8b1881b3003400f832d0246142425682bf113a042403b959510a61ffc42b884f10ba20843c58bf900eb0bd437b86e30216484c35686b305de0ae40f28304803f0e7451f800d02460cb425680d9193e017464c811b0646527c87183d50d5a007a02ec7fd0dc6048c19684ad0a12158c258908124b601d4429885700ee1ffc420884f2a4e484c35b85d30be621a43ec87f300ba51cc18240d9801a12b426882e719320d5492d8077168d01d627f8194808b062c507401f801a042c06c4011818201fa006ca3b06f22fdc1548011186e47840068045193500360068b43002230dc1bc8bf723c20aa451d8523002f0b9c1aa4011802e00345a18971002205d200bcc9b00222b341bc8bf72a9a28ea008c00d16860d143798971025e0ed492f89f106420954092400d873a10f40f48011049a1bcc64e8135087a07a4008824d24be0ed425c8971001a005ca0e96d1269e095418186e105c615b200bcc9d026a10f40f48011049a049c856800d24be0ed425c814b147601dc4b88bf704aa005c00f968b0dc204343b89152803f389c374852f1a09005e04286091c4e14943708d04801b04d421e81e9049a497c06283b50972052c64d837914760cdc03b82ab12e2003400b840b0a02017c03a847f17ee095471384a3053a0b6c1e487811a0a1bec35a8e7b0e9e39f2008cc9d026a28ec1bc8011003e01a45fb9295087630da09ac43d19360de4566819d00b5007e00b800d087a326c1bc8a3b055625c4149925f071a011461b401183d2007c0428011022e0a0c01e80410dc20674a68813524be507495e401f993a10f464d837914760cdc03b82ab12e2007c7268e3d1bfe1a34343819d1caa2fdc39b843b1cb230dc09592c5257a0c0c17086e0887b0de451d8337087a2b34aa08bf6887b10f40a78c36887b0de451d8bf708770cdc1ca878b0396134c207429d903620748f387ad026e03d4084849f01660a746454437882e0f7221ac4a907610b260dc85ff02560d4c308823d03ae0c0c139827d0c560b2426c43f985f20f72022c50f0dee0cb417a83c92176205c40d86c50d5a1ffc8f3804507f225fa219c04d07c510c61918be2885b214c42b87ff109e1b4c9428d6c88430b9c20b8000883701dc19b80f5079203141c691c08833105c24b44118bde1ab410d440f865a048c03b82ab0bbd0f6600094d907b1102e85683b50a01102620b8492837f069c0df44018562176a160c15f058106260c48d48840b08141db424980e6092215bc1a9056d0fce1048c4482d3055c0b442c98b420b221f6d21b0ef903360669038807300e44b340ab89fe02aa0cfc55f033d05ee1a8817a83b3486c0ec43558c224b320a7c38106a902e605c814e87d3108420443e38842103a1efc42108150006224800087bb110400043d9888600021eac40100010f3e21a8000878710cc00043c18c2600021d8c60f0001020e0418000874717e400043a18c0a00021b6c5fd00010d9e21b800086c710fc0004349887a0002199c43b00010c8e2898000863f106c00042f988320002173c51b00010b4e8d0875e857f) (ReplayFast.packedGroup 6 0x3df404580f301d603c47078eed1d4200f4060816b1f621a6c9bd82710dde1a647b48f43032e2d242d48f5882d73df40798e0f047251ec1e080e9895212b421240898f8609ca016c02d0c7205e4345868104da09bc32986fd1f623ed47a1816b054e03bc707803f288a065c7ca8207282100b6158802d1d4205ac15380ef1c1e00fc92a402da63a3ecc1588fa304d6030405e82611e863da430e81e71c1e00b40748089011a3bb47d48fb70e3236b4791855b02de20140a6814b0da212ac3cc92eb0965079e15881e72d163bb20f3cfb304c23da430e826b1e8616c406081eb1f6a1a448a294010fda3ea43cd88a903cd07ae34294411f6216cc7ac41e78b6211a412b419780fe065a0f1c27508f209ca0e3c35d0019068e18f8065000102362d8873728be12da045c08d00a2001c060808b055212a458f418183ce2c7a046c051000e030404640a5916a2da2046c3d503f60aa4ad584ab163d022e254845080c312a425684a301822d9465b8b6080af18740304051808203cc02080a500a20b8c0458057001a0b5c416921880af022c0288041014a0b5c9d740518082014402b81f504163d2a02bc04100a23d1c0fc8f6c808307a40458051008237e40d18e011bf637dc0e381f312ba37fc70482e505ae38340118dfc80830604046808b00821a2408c80510d06092c0f482750d7e50040f182ab1e8e3de47bb8f73100616bc02b41e3868612ac1b441a5ab4e0032046c041011a49ea0c0c0511af607a4020818112ba19f40bc940101163df47b48ea11f6a087c7d4418181163e8c7b48fb303020b9416b8fb700463e12045c0510116068c13281a5038f37440788dfa834b022c02881a304ca06947a380ed1d1d06960fa808b00a2068c13282ae83471e84052c0a503de07d479940a580a23fac7a3408b8082022c046c36303d22222045c08d0346022c0208f330d121a0c7bb8f790c32029423294011005029602081e9100e00ec0e38f72811707a402081a3011a02940f586890d0609f41808f3f1e82186493d808b28023cec2d7846928a221cc425916909120aac143408b81d63b6c02f808b06ce4824a7341a3811a01446bd40a5811a01446bd80410d12010404681a300a23d2c3868f2f1a8e06ac0f4827d06023d4c05286831eaa186412684230bba58a44048f4e834701440d18f4703fe3cba0d1c1f303da3cca0c0c05111d902360f4820c80a3010402880410bc207a488489f480a317840f4944a808307a40f18051040207dcb5f8181011a014410081e303ee5afc02081a300a2078c0fb96bf034a03da0fbc1f703d63cf209ec65307d902369bd808c80a30104119821100a207a413380f71f7e04f2028c21104660104028808d04ca068c07b408d83d2001a028c2110466078c02081e9011a014408c8b1d0152515488495ef0b264634b04405184ca0b94028820f1f563ebc7c180231ec5084602081e3046608d41728213042207a417183d704b607dc7a48f53004608347a2402386be008a12dcfab1ea23e0c00382651ec609fc1af82f710c108d61728213042207a44ae82e307ae099c11a81f71d363d8c7c1809704fe0d7c17e42359e923d1434f80fb06be0b0c3f9880d05560e12119c2d70081084e7ab81f71f5d08467a681f71f35078e0208f7503c63fe47a381f11e660b947bd81e9041a3d6c108895d1d220b8c16b80971e3a3dac9d780fb006251cc3fd87a70f2e02d40888465097a3004188421183d207c4799820d1eb60b947bd8f6f1eee187416b93af0a0d078e02081e9034a078c18680f7041a0804031943d0d2a4dec003420d84b6001a0f1c1a51ede01040f4944928b251541008b1d1ef2257412d82e51eee4ebc7bd86190a0d069602081e906160b5ca2482008083078c0d28f751eda08440208dfa834b4f9c0f481a483c7078c2ab8f8d03ee3d2a0f1cf7507b63db20d2c1a504e2001a020d3e7008207a4a3041a5a7ce07a40d2820d056601040fb94611e9506967c6820b03e6381c7a8818180c6078c2f28694827b09c43d28b1c81ef1c1c022c3770019007e1b683f8801b0604022800d00f204f400f807704b208aa006c045237204f407b8181034a011400685090d9a2d1cae8885301be084c53e82d11631084e09e80f7008a007c0a7822a81ef03dc02284d10d9a08cc42e87af042508ce0c085092859084e0c081a5042612ac0228233029614241558337027a007c410879d0792463c09b838d023e042420d80b302e619542af8c330dd60d1c8a44233895a0b9a109c569008a13440c081a5066e04f40ce8233068e084c5c08ff68467007c0c08c351b922aca109c3370dd60d1c7fb8d4d00ca0a0c04241a5834a03de07b800c834b12b400f839904b201120adc52d0da904f6158813d04260ac400f8045186625a41644143869a1bac1aa814f09da53740ba413d808a12ac09e401f803e050c414800d0302142402286cd061e574442b91e72d720e94091835505ce47e4253810902b60e4a0a1c01f06de0bd40228181066a46e411a8175001a0c3c1d285470662466200fc0452372007a09ed1b9001903de8dc80458302050c022801f01ee04f423a80bb196e110c2518c86808b01140a1813d01ee0604aa68bda81ef01140d280f7073a30ea07bc143003e20a40a1801f034a011447280f715a106960a181a5003e20a405d829c834b)) (q (ReplayFast.packedGroup 6 0x9f4a44877f212205aa0aac1172382044c83f834f0c12030c08d8163262e055408c86890aea05dca87829101ce0ef4143416b89e21d8a08ac2150ad9040e1d8842081d703bc75d40d581d61eca061c117022a470483f816301a6052c0b280c301aa003408184552aca182c12980d30902120c5e58cdd2912058416682d908020a942c485bd05f613040a0cec101de396a08ad1c120fe058c0a5816501860354006865903b1040e061814b238241fc0b1816501aa03b6b40800c81ab0d6406a8dbb01da04541b240d586b20354081901f06be411408ac2dd02f20432081cdc101db02a43bf40d586b203b405480ff01aa1dfa07fc0a90206180416c806903821dfa076c35b06ba11940698eaf20220b8408182dd20423f142da8033036e1f543d380b50122009c02f80ef1c75034e0d681ab243600341b280d301d70d741ad901081a706b40d5921b001a1ecc1b240c3a0fe470406180d302261824158834e81ab366c1ad8dc081a703b48e080c301a6035483f816502c64954051907f02c64c5c0d481a7069e486c086800d0ef203ac34582bc81db470440080c3823641fc0b28163262e47040a5816b01860b6417082dd01fe1f0c305811500d2139c2788d2b1a2e36ac192871301da13041588d8c81ff09cc086950f0d160ac492a81408187046c83f8163262e47040d980c306ee00341b2828707060ac492a80ff021a543c345814081ff0b8c971826d0e4e070c4df80fe8387414c1ae9014818706cc8e0907f02d6046c0b2816302961f0c305825f227201a405480c30992162c5519608818726fc0618d1715461dfa061c0ef1da23a9475581ef018506ce8e0907f02d605940b19317029606cc1bb860b0e660a1c0e183bd0ae9070e75980ef1c8d06ce00681b304e60d940dc92550e660d6c10141b3801a02a4305877f0e66080c1ad8dba82d755948e04141820e06c208ac0a9105e1dfa083c4a911dd02ae17c8000805b1a1c016406f84d60ac4016868f0d0e01bc5b281151e823eb40f882091eaa494c705406f805a1a1c34782b104d6098405b84a5015601bc0838b612d16125a083c0b704c209ac158802d0d1e1a1c05581071e823eb492981f11ea901be05b826104d60ac4016868f0d0e02ac25284e909ee13d4277841700de30545b094e7020e0a847aa40ab894a06c4055800109ee13d4277831f082e01bc60a8b6101b609249fe852b1bed02ae1fa82e7064603446d680ab021257cc17982f1097e093208ac02d05622d9408a814100ee297208ac2b116ca26ac01686870d1e09ac1308115298a05ac20b81e700be125a0b5cc1919be539c245855c82831a3c158826b04c237e47038df50c52081c0f88ddf1bfe37dc0d4806903ce2662083c02d094a1a3c158826b04c209bc0838f3f1e623cf492986190ba2472c797866110e5041e13582b1005a1a3c08a826f020e3eac0f892531ea504569298d78820f16c430c864110ee1f44439884b21e200b43478261020e3d8c8a2885f1dd251147904107894a10e2045c01f095212b425180c119be03a405e80b7005a006460c82a9011606e479981070d061fac0eb823c8117007c06080e9095a12a405e8c190552022c79981bd045e08b403f8ff28117007c06080e9095a12a405e84a319be306415480b7005a041c341839d011633b2083c051056e092c1f88f7926f603f47bb81411bf5022e7b78f75070610ac0068f73299a0f7a00fc0c100ce05ac03383d50182014401683c1003e06b40d481a7035610bc1cb867f04960d4400693af007a022c08381b30b563d8c7cd835f1f05041e79c8f3506be3cc2045c7cd0f9e1fc4156838303863d7a01ec9b10956271a00fc067003e02f405b808b06060884116803d0782065c01681150f8a041a0cbc4ed09ee0f7208ac2cb059e045433f86530c9213641f282f90bd504560e78694807b08b418180bd01820ccc01e8115221a044c17882cb01f1022e060801f00ce05ac05b89f50782022c20b80da811706c404588a7042e1a540e79273231a035a0b5c31f010227d403483c1011700040d8823f06464b8a033c01f06520f5405e80b701820144016808b03f603ac0b58b65094a2d8420b81e70032065c4fa80670c121c343418a8116ce124402d852d0cba02920cbc3d501d607ec02f857113de065c54041e7882e02f406081e682d7014406083d501d6007c05e84ab093e2dac20b816b03cf0c0c0f38115010a0f620f3c2e7097105ae1ea80510956127c5b580c101d607ec045801f065202f405b802d02d6019c02f857113e62a1c0cbd541030105ae00c870d0d0612cc06a83f0803f007c1e0801f07aa0304028808b03f63db40cb83b102d5065e02881fb01163db425583b116ea0cec4f940eb921612ac483401f817a030400f808b1eda03ac92c81b1032e06b42c881a7283244320cbc303032e0b9c09584c0832f0c0c0d880c1022a36b4971874281d7007c0458f6d01820f5402881fb017a02dc00d831f00ce017c2b880eb07ba0b9c25984ab02d7415c5b340eb80a207ec1dd808b1a9600b419987530345019e18f80191eea27d40d88dfb0f32019c4538f470eba3ddc1f98f32803f06e400f403d81820ccc08a8dac803f02f4b67824501020f1c181823d003e4dec34a812b24e5007e3a180c104ea0e5c32494cb02263e4460082e7003e0faa016d31d005a) (q (ReplayFast.packedGroup 6 0x1b472a861d006a385c2d8803b00321f9c3f687d10f36217c6f8871908ca190200cc0a1006a01b472a8247013a1f4c04480c501360a5414c804d2c7a388c727857906b20c5400c82e129a102760368e55006a385c42f82e11be102266f38e4d008602741ae80891c9d0276408824700da00d408680b31caa393402182a31a16343cb1e809d013e0e2439a87392aa22112050c06d1caa00d470b82471c9a010c724835f0af60034b1e83770192379c044c9b71bfd00ee0368e551ca211a401a8e171ca200ec0368e550c3a201a02bc709218900d6036804304d6015c728846f0069015e02b806d1caa3934021826b1baa172430e804f0e3237c487080ae80af0b7c23280351ca2013c0368e551c9a010c1358dd50b92187402b403580da3954726804304d6375404b803521b61e8c87882df011258f2036c0430d1a396a030c04304de091c2b68e5a808f01b439880431c9a3954023826b04be17246ea8e31012e18742438e51009e0b7c02bc2e91c9243846f840479caa385c02b8e3106e2011c72985a50e62422c43b80b90fa21c6442f8df080af395472d8e17008609846ea80330d0e395c2368619100d011e021868f1cb5010e02180a90f8e010c023805703d2591cb644057808601ac72b8e3d01e237543e380a11bfe015c030964700d234f41e08e4f01b612b41478cb70685018602b80471c2e38f472a804300d6395c0788dd50476388c1f080c1093e07ec65b841c80af011c71e8e4d1bfe03c46ea87c705520ef47278d3d030e08ec06e80c1196e0602023c04300d6395c72a86191c7a37fc0788dd50f8e09947188285008e388c2eb8057067e1f7a02bc0431c7a39340358e570556015c72c82df1c92051c1af878c80af16b439b838b2115011e1328e310b7e011c0508e4d0bc201a469e8145038e393a021ce3d01e21f1c6ea804303d204fc2cb8271283a1a52021c0b91c7a37fc0788dd50f8e394c68680b11caa1a54030804304ea03040b38163284e258c1b982ea8087099471880570086388a030c04900c209140de80108173394c728842b036102c671e8e531bfe03c46ea80b11c2e05e43248653017a058c6f882f305d61a9c2e788cb085601fc72840b19c7a03c41388dd4815f0b7c72440a98d12396a044c35f1c9101b63a08e5a80d71a0c72d404d9bce38c48a28e5680730014006803f035600e409682510f8901160228005009740ac0064045807e00e409687c2800b00fc01c812d0f860d6401f8005007213dc8948492807f011408b803f000a00e4a05808909ad00fe0028039025a034c213940b0f890016002804d007e0434329856d01a6136a01fc14b00d6063c026803f000a00e427c84f709e613b40d3804b074e14e427c8d0480d700fc026803909f2060c1118d04809b0014022c163084e06b407b403f807204b40a5803f02c6109c86f818e807f0014139804b007204b401f8183075206e4042403f84e606e40034005807204b468d81ab0332109c00280af007204b4097810109f213dc27984ed0296063c0b2853f0fba00bc022803f04be0ac402686850ec1013627b84ed009a1c64054404d820e01b201fc03f05620212022c1ab03a2064405880c3007e0d6c06a8572805f00bc01c80050356109c0968045007e0214b5183c1032e06fc13e811b1801011601781ab084e0ea2017c039000a06ac0a5818f09e602bc0b2853f04be040409787dd09da1a3c34382b1005e0bb4267824c805f00e409781010fba06ac2138719032e2224017872b11120394006835b06561304126829f1e0203847244005807204b4097810109e600140d680bf03061f140cf87dd017100160358005007201ac06980bf0306052c2af8427008a02e402680b101860d6c06ac2510019030e7158ece81633c0c81280e31d71013601c806b01a602fc0c1814b0abe109c02280b904c6030a022c0d309e6135c026803f0322001405880d5008902c63bf8263177a0dea054c0b105d901ae01c84f909ee13cc276814b00d6063c0b180a9069e039c026857302ee067a073c1b5029601ac0c780a9069e058c2af803909e6135c025827305a61dfa054c06b0296063c0b180a88187157c01c84f909ee13cc276814b09022f2c026819f06f615cc3bf81a7021902a62af803909f213dc27984ed02961a340bb8481033e0dec026877f0ae602260d3856c80d700e40c180bf035603da01cd1c1007201aca2291c120fe00e401f925500d608b402f8163011101ae06180a900d5030e8e0803900be00fcb5183c124a902a68e0803900be00fc83f925502c6086410e808880d701ac01c91c1007e0892035d1c1007200fc92a82b1047900e6061811b20fe05940b193172382052c08b811302321a3c07381ab00721f0c304806900d602a407f82d903aa090408a8001095a350a08ac37502a902a60a5932d0232470483f816302ca046c06180e7029602a43bf908f09e23412073c68f0d1a045c2b68115034e0b7400680e725c6172c0bb848308ba0f8c051806b000205562758d0481cf06c4073802f06ba0d6c14d900e823341fc061811b02c6052c0aa816b0ada046408a82dd05c619fc3448575090a00341cf831d0b2e090c115828902f20e6c97180e682d7055408b91c1022641fc1a78609018605940b1814b01521f0c034816b0cfe1a2432981790c564da41a583fc82d7) (ReplayFast.packedGroup 6 0x2ee002855524ce20a465b856913b641f452c40afaa9a305204cc3830125025eb2683aa81131ab48bf405385a23082024c245047a018cb514035806a0d02022c65303c100d60028035084900fe17381e4806b1374197402f81c61a52002c0c102f200d401f810d000a1a1c0178105137601240224005800a00be0bc80c10a6202ec0ce86c2800b05e40028691018200d401f810d0a62157c0b68053020a26ec01785330edd00464448333115500160bc80c10266001401a810d0b7a1a3c0d582a4800b0304008800505c63ac2038c33700d701dc00140538296014c09f865a80230044035868b00e20304086809713750046008806b818200d2008c08907420ec4038868f00d602eca8d80c100d2004488882a4811301ac05d81270b7a03040348105002210ca038c95f007d01ae03580710112428489180990eea05e413d408981f202bc0a28133000a078c01d8088828b1a3c09380050549049e345812681f303e4057c5bd026501c62af807081130f940464071828a0e841d883a32a3602bc038808921424a0c89140af87420e8c035809900d6023427886ed015d05161d080f98d0a1a0c33e842f01f104fe0c38038827b0d640ae413186b20652006c13d001904b61ac936882530d6412a41198a52003208bc189001904561ac828a82270d64102410f8a4e0032083c27900190406189800c81ff058400640f984520032079c3d3001903c60b4800c81df0d6426240eb86b21dfa073c35908f903960bd800c81c70d640e740e18502003206dd0f90019036637f800c81af0d4400640d39e2a0032064c2b50019030e1b0800c817f0d6407c40b9891a003205ac3590e4902c69cc800c815f143400640ab89ca0032054c4a10019028e231800c81431af4006409f91d6003204ec91b0019026e90d800c81335214006409786b244a204ad4cd0019024e58a800c812348d4006408da3b60032044c3b9001901fe84b800c80e31cb4006406d8e560032035c157001901a60a8800c80cf0b340064065858a0032030c2cb0019015e1d7800c809f0d64113404d8036004cb514049876644a2023c4730c5e0fba01ac1790069010e1189004807f00142a0403b84a6003201ac481000a09f2019c14b0cb606a429785350dc200cc02480071b5a1a9426b83230bce0eaa019d6a702e500c68c6800c805301a43cc89830252035a011d56901b21102008c55b033a05c2003c049002100160028865000d00661d9800c8013267c0064007800e172c02788c9000a4b8c03f83230ee615ba003c00525c6172c027807f06465a2436382df0f2a23240dc8029034e001c0a5875b088209c4132826b060602dc18f857300121a5c34a875306921014379800d0982000c0799008801318b42f183aa800f001497185cb009e01fc0dc819d2ad209ac0334005817606e40608007009e172c0048277003200340148031033a13440a583e30cb60b8c1748005030a1b9c011403184da07f2011c715078613ea004c1b9018200640068023006209b412f804f0b96232424e85cb009e232401481a705c60ba416e811b07c62f2c29889bb033e05c422d80a3033a0c7c01f8185136e01c418d800109d61aac1d581dd0982000c0758e8100120d7c75a403183720304003c023000e06740a5865b0072061c1d4402383722224027808500520ccc03285cb034e2324011848308b60f92011c1a70c9a0f9200cc02300321cac01480c10cf205445c781a12912598c1d440238e56008a00cc72b0032008e135826d04be14c41bf82dd0cf100660dc8889009e021401483330692068c39580290cf20544a4484710eb21a52004c0ef0007010c001826b1baa09b472a825f1c6218740048e591c9a1cdc04b84871ca216b4011908b1c9221ec16e87a71be200c405a84650c89000e00c8e310006018472a4003803238c402182b11c9a002472c8e170b6a1cdc30e908b011a21cc43b866d000643c43e8963d224e0d641ae8e4f0066388c0ea82970d0a395a019c2ed062a04c42ca93f8803339340048e591c2e16d4021826304c239546ea8737006602340db85830c321f4c72b888f0d0a1a1c0cd86b880130064718804304c201b472a8dd508da01341ac80191c62010c12f8e17007637c401a87d70f361f543d387d30f6a09846ea803300da395402380b50012024c4c28de7097a509c72b91cb05d6396c02b8e52809b0064718804304c237540368e5508da39340368e55006a1f4c40880191c62010c12f8e17007637c41c487390e6a1f5c3cd87d50f4e1ed41308dd5006616c43568d0b1a1e02d40048099012a261408788430a0a20ec261945107ea02e40358e56807700d43ea87a70f9a1fcc00c8e310086097c70b82611baa00cc023803b0b8e132c3ba871905c2119472480b5001201341ac82c30d3a1b6c1b082e706da02aa026c0191c62010c1308dd504be385c01980350faa1e9c01d871908ca02d40498de70122011c26587d70f3601b40268e548077042401a87d70f361f5441587a70fa620443e687f3003238c4021825f1c2e09846ea803300da395402386ad1c9a342c6878e5108de34bc44280b5097a02440048099012a024c6f382e11c9200ec1ac804da84e097472b85992396396c3848e5280770b0c1c486a10e7213842634035803238c4021825f1c2e09846ea803300da39542d881b68033)))) (q (q (ReplayFast.packedGroup 6 0x143c1c18c430bde3e1c03b8345150d015e00280af0dee0344255817c8097001402591bf00b2565442a917d123a0002025c0051fa6009402c833b0a1e012c35a800107061c74621891d1d3201e445785ed1046019c261404b804a02bc02580a716e1012e0128059015e01dc0008383076a30941c88e5c808b009402c8109008a012c02b807900ee018402c833b23e202bc0ce805b150a0f041588520809700140848059067602bc0258caf03a60df41e6404b80c201160028109004a016419d850f0dee02bc022804b00720e3405a8ced19f631a40ef9383081e07243dd8b77214a44ac05140b5800a01640e9893900fd019e1fa81b08097001402c80af195e074c49c837d15810116002810900b20cec37b80af23e201140ce817d00b6227455d404580b2042419d91f10a1e02bc01c838d00020e0c09d8f8118c5009602c833b015e01cc0128109026e01148f3881b00ce02d402591f118c65a4400040b580ce0164039833b004a042409b91e7103601140578c6901571e2c6154067800a0164039833b004a042402286f7015e015c3238061876a00e202bc0590676042409b91e71036012c01c838d22be015a012c06700c21bdc00080ab03720ac40128345016a52e2012c05900e602e419d8c430a1e02bc6318025027502e67e584568157001402c80731886034428780af014212ac5b88c63071e103a033c0610dee033c039806700020244054c08d0143222492f968b24aa056c1b58a008123016419d86f7015e31a409184570dc64a741c787b90d5a1ffc146408d868a04ac92f86f3076a4a5407e8129043a08641394067800a016419d850f03a615ac42b884f00e6479c8ac92b10d5a047c22b885d0f5e208403080af095a019c05284ab094a0aac20d8ce30166056c1b5407f800a1aea033c00504361aea030c00500e6016419d86f7015e018432381d322c20f32030c00500b201cc19d80612b2a215c42791e722b2138c3e491be80c3001402c80af033a016c03986f702fa310c5da80931579012e00286f700b202bc02291f102f90116002805903a63b7201dc05900e200ec115925f252a04c409587990dc100ee02c838f1322206cb48878b164d0006002805906761bdc0a580d7001203b400c806d01ca024c03080d50072012cb00800d049a00ec085826502ce02f497080a101e203f4000403b8126052c03680192c020034126803901da00ec004806701ae011404684af09d613d40e292e105e6171c000888907b9000602c800300f20002022d1bb0d0e0112025c0ed01aa024c00c80d700b20cec37b811700fe012c0558677049a4c2c0a04031806201940488057027e0382051c3c10e45025e05b857309760c0a03dc2b1017a06e4024405f8eda1b9c387824f0d821b3c37091bb29250166002805f01ba016202fc00500be01641ce90ee80bf01ec02c84ab012d00360048067003200e406980ed0076003406a806d01ae052c15881bb015202e402f80f0812f00144f780971426001402c8a5f2bda217441081390316024c5124097800a01642a380bb013a45bc8c58a1280f7001402c854701760aac04b80a309a2053c04e80d100f63fb485b40a3800a0aac0f480590176297caf6833910ba20841e58383020228940c58a12812f12ac02c407b81760e0c04e4059817602bc1db80590d9a025c515809d0eda286408982a920720ac44f981cb200a5124b608e6900f60b9a04bc059029e02ea02cc09700b203fc05788d301760086002855b096a1bcc1da831924be409c01c86e100424e842a84097800a02ec02c812f01fe02bc5388a5d076e234c535839d14e61ad4051891d115e208cad9899d07ea025c24f8a648147016405180ba80b302bc09380bb00b2006400280af14ba15345388a2b0dc6125407f83b70b1a29ac086968880b300140578a5d0a9a29c451586e3092a03fc1db80bb007201642c68a6b21c6043635685811e0d01660578a7100b2156c53587030289016605d8039015e29c451586e3092a0edc469814b02e605bc08c8a6b00b21f2207fc0af14e20edc05d814b09ce13ac276810d064629ac099818d007203fc0b9811514561254371839d14e616340874115815e049c00280bb029604cc01c80ff02e613b40c980af14ba04341918a6b0a9213ac53883b70d6a04ac3748a190f320aa4193917f00c903fe09980af021a0c8c53584fd09d629c42978145015e234c05d80ff0ec6341408a4145815e158453986b5076e28aca9380599142208402c8a18826704cc1da80ba826702ec00c80af14e228ac3718495021a0c8c53583b70b1a049e1ce8a72821b001405784a914b9042e00c84eb09ce043a082c4ab157103e600280af0d9103ce00280af07a1025e21b841707420e8c5d88503012d038e255844c818300142a3854507f502ee00280c10176037625583be8177001406088d7000a030405d806d01ae0e7406e8a13143a592c50d916d02a6285206ec005018202ec1ce80dd01e612ac530964b14bd037606084a501960e74057819d04d203743b68eec8183001405d806d015e06744ef926b14321db48b680cb1aa502ee1ce80af0176277c1db8a192a0629ca05dc4ab000a0efc53089d914260e0c0bf40af821600144148cb7015e02ec57240af800a15549338cb7015e338405dc4a9088502be00280bb196e15a426e80af089d) (q (ReplayFast.packedGroup 6 0x5c3218f04802f001c006800109a202bc011800b1f0e067400b90a1030e5a2c823803b2129005e095929524be02f43cc400b800a000426880af000e008c02a800d0f2a093425c809300160674050925f06321ca405e84d50f321a3c43c802a80170014057800109a2001c12686f301261e5401180550016003425e95f31e3e3ce401b885f0fa61ed408880fb1efe06b41848d050279003608d8000800f000408d8007012a532c0a5800d035a06ac047804f01ed0036a65814d015e008c05b80bd0562022c0134007815e000401180b7017a06e408d82b1033a003400b80d301ae001c11f879901e1001e05780230782181c2fd800711be1b1c0618012802f001400680af0002008c0af80b70372046c26882b10ab612d40758275106a1ab43638013035a4f5400d868905520332009c0af033a02dc05e81b90562135c09285fb047e09140ed82db0b45003605780010046067405b80bd0372046c26882b100260aa4006832307820204b44863d296a1ab41e78017005e192400d83e5012d006e4a58949249a2512006c0af0046067405e96a3009a018c00680af0046057c05b855b096a006a009c0af0002008c0af819d016e02f42ad84b500265a8c0268063001a006e05f80eb000e52d446f86c7024a17ec3398e74802702bc0ce8001004602dc05e811b0102004c00bc0d301ae009a009c001064652d41e78073078202bc000832303720ac401786490046057c25a80b70ab603ac31e96890026033434c86730d4d004e00283c1015e000419181b9056200bc02c802302be12d405b855b01d65a24356819d017a02cc268867f00260c641608419018a061c01480f50ec608f43d587ad0dba0ca4427881d0e0242541e44013800a0f040578001064652d40dc82b1005e192431e8023016e02f408d84b50ea21d340198573035a3f9400983830079004e7e49033010e2c12000c0170026000403f801c8003001400e80130002006c0a191948037001400e80130002465402c80af0eda053c00d401d802e004c0008059015e31a467f814f02861db400dc259033a46ba00bc0130036007402c80af18560aa41ca843b0a46005c5bb401d800a006c02c8123002614240e9856b095a215c42e91e71042463c3c582e706aa2c9a00dc00500b2004c00080af19fe1c0c0e9856b10ba20843c58c2c8027001400080af1fa6004c00d801d0e0600940578b7518520164091832d05ea02bc15483950f16550429185df102e206c57d83c100e61ffc8f393830e4604240e482ff0572002404482ee804b007400080130036016417a95952c9e0afc256885d00d201cc410878b00da2c941e08723004a0064b00402580b2565442e88210f16214c06f889d021212b40578135155e0dac2528052803b0004009801b00b20074aca964f057e12b442e80731042040c3c58005001e035c0368b1f02a62c8200ec0050002004c00d8fd3015e1db4007801d004a0e0c04e95ab033a3df200ec0af12161db43738059054601042668b23070645fc44d86ad05ce1c3a00dc01d00b201dc15f843b015e006c0208c25071e1414207401d80b201dc15f843b015e30a2009c005000202bc00e80130826319a009c059003a01141158077066e004c373876d0036133402083831cd24144444944905ce2a7c0214041815e027404f819d0059006e3b682ab00b201dc0578041207206741c180b0802702bc00d801312b2021400284ad02064502022c045001f0d5417383530c220ac40dc807b2d9e012413e8273020e003c0964045803a000402c80af18ce5654429885d01be2084022813917d1011602c806900da2fa41688abf00325804006401d8132000402c80af003a1c0c025805d2b2a21744108045164a3224049405d80b202bc5ba833700ee011440d91e7231e04dc090810915f630a408083b50722028472e404b803a0004057804b00ba0ac461480af1ede067404983b5062d017605791508097001400e800100960aa40e6404b800a3f4c057801d0e064c0c025819d05623dba025c38d068a02bc00e8703025e00e4190892b08220192022d5e900b10096057876d2b5640e200ec0af029e06748d84001800a0094025801d0dee015c022805d00c20164aca885d1042592c033813900020412033c04b003a017402c959510aa45f40578067123a03ba033c0450dee009400e805700960174030964b00022a82030c0592b2a215c42788530ffe0cec2878123095a062c03a82be80bb009402586f7003a015c02c80af00ba01843fe80f300022ab2030c6e300b2048c19d80af07061634783838f11362dc440b83c10ffe49d4391405d8096007402c833b0dee02bc07c8c63157a00041c1891d116220843f083c48097001437b8025003a015c02c850f0096074c2b5806101a2316c5b4805d071e06e4158842c80c312ac025405780b207a412680708097001400e8045004a016419d86f7015e191c63481230dc60004048838f00f201dc5bb82b103720f0411f81c9060e1ffc40b80aa803b012c02b801d00b700140578ced093e12a467a8677046e0daa00ec0050dee009402280570002007402580590a1e02bc0e9856b10ba208405284ab183a56fa00ec2b1068a007202bc005009602bc65781d3000a016428780af195e15ac42980df012647141e6404b8096015c04986b500b202bc0ce805b0676) (ReplayFast.packedGroup 5 0xb52004c12b01fa497a001c005000600040578453084a001c02c84d10eda1b3c3608159080646ec1f384732926156403b852f0a7a1ba48868e7307ee0be40564003800202bc22980070d5a016419780350a1e052c0018403096a156c00482d52106227c8a780230d8e532c00b80b7249611cc07580128013001400080af006a000c2018453002a0082001c005097a00040578035065e10940038059073a0b1c1ff800305aa12540048473049a01aa004c0070d5a016484188950ffe1b8c2858123078206e41588723048a072416d86d3060a00241ad811c800700040578035065e04bc1da925f0006029c23940038de6001c02c81e900ee0cf400182db1395001e0008059015e0e7400883ff0032100c005847300ee003400386f3076a497c049814f00720cbc05086b51cde399c1ae81291c71001e002800d00b2004400080af001611cc03b8019080610940ce8035000e2224702400d8036002c3b6800d1112001400080af00220064201842507ee0164005847300ee0e741ff880b0ca60fa4739401b80220004057800b08e6016416a80770032100c1ce83ff176a0cba005c001015e0044229800b02ea00d2005c001015e00448b7832f00361254005401b800202bc008845301b20234053400b80020e74057801107fe0064201916f065e1ad40a5805923e2042410d82ef05aa0ae40918bb5210601cc03c889507821ffc00540198236001400080af21c60056074832280230014057800101d2001402c850900020e74060856b10a6037c057828709560dac33b8539002210a40d292bd06d218342264011800a003400084ab08960e741fd80590a1203042b58857109e44fc20580d0801b1b9c3b682e707621c3a005c72305ea072418282ff0dc60e3400a9601073601b2003c2e707622c4a000c39d00b2006403b800109a2002c00680af0036067400b8383000e33fc02d8090800f001405780010046002c00d8017017a0e0c0ce801909a2001c25a84ad095600f4252832319c618f4a5a802106d6117c1f2801100ad006e00280af00b2000400c82ab09a2002c0068095299657cc0288383029600b432380e70956147c5764019800a002c0038001015e006c00c809480370014000800b000e02bc00b80198706029200bc0d70031002e00680070002016405784d100163e8c0d7819d07020084050832300f239a2005c0050002134400680070ab60164057800b237a1ab400b833b066e13045bc8b75012614242f740178002003400590a11f0e005c00cc0af033a008c00c8118802f00140578001004602dc05e800b001a42842ad91bd0d8e1b648dd904f1f0e057c25a80eb2026))) (q (ReplayFast.packedGroup 4 0x57cc06d8065001210a4b5c913f08a20324225400d800612ac0028001073a0fea005c00d001e002a006c005000202bc005800d000e1ab4228845909a2011c1f783f705ce0ec436786c100be1db437391bb016e02f42ac874505f215ca006c00500b2000c284800100161b34060856b10ae479cb5c800d095610a2006c14f0017001400584bd0006016400386ad113204241ce80cf2102215c8f3884f0c5e0fd400080af01d20a1c255844b001a420c1e08429036204ac04080830c12009c2308408801b001402c80070d5a0004225807d08a1002e0028001015e0a1c002814b00b2000c28480070d5a0004004841f0896034436c86c70dae03042b58857109e479c841807d085211443de83ab08be27243198124801312ac001c0070d5a000402c80af08a6000c039800b001a100c368832f001200d2006c001015e00440068034802300140058007097a36b40088003000202bc2128435007e22241a9807a801b0004057800b001a0cba005c001015e004c0058034802700140088003000e134436780131c8200fa009c003001e2222008c005000202bc212849f0819002e00080af065e002c018922924be04fc0018001015e114c054400b800601cc00386ad00020164057800a801b0004057800300e6114c00386ad00b20026004800ba53a) (q (ReplayFast.packedGroup 2 0x240a485650c1a1c74ae280c706ae001c3568003001a151c02c85092ba221548be873b0ac618bc41885af0c36119c15d4009800a000c02c8509001a574442980df0002003c1c69597019600241b4400f800a000c8df80050136000c02c8509001a574442b91e7109e02bc005819d000e1ab400088990212) (ReplayFast.packedGroup 1 0x5015e0004001800b033a001c01180e9095601bc00f4007800a000c005800101c6000c02c8509001a574442980df0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36075 : (runProg 6 (evenMask 217) (s36075,get4 s36075 0) p36075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h76 h78 h87 h90 h94 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7535 u94 94),(R u1 Z3 1)⟩,⟨Z1001,(R (R Z4958 u22 22) u76 76),Z1001,Z1001⟩,⟨Z1768,(R Z5544 u87 87),Z1768,Z1768⟩,⟨Z2664,(R (R Z6770 u16 16) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z177,Z3820,Z177,Z177⟩,⟨Z1150,Z5200,Z1150,Z1150⟩,⟨(R Z1992 u104 104),Z5720,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2870 120),Z6888,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4266,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5313 u22 22) u87 87),Z1382,Z1382⟩,⟨(R u43 Z2244 43),Z5903,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3075 u64 64),Z7118,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,Z4562,Z750,Z750⟩,⟨Z1518,(R (R Z5423 u22 22) u87 87),Z1518,Z1518⟩,⟨(R u49 Z2496 49),Z6450,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3306,(R Z7345 u16 16),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7632 u64 64),(R u65 Z29 65)⟩,⟨Z1023,(R Z4992 u76 76),Z1023,Z1023⟩,⟨Z1837,(R Z5569 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2699 49),Z6794,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R Z5223 u87 87),Z1167,Z1167⟩,⟨(R u40 Z2054 40),Z5753,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u49 Z2911 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4340 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1409,(R Z5333 u87 87),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6062,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3137 109),(R Z7183 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4614,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1589,(R Z5457 u22 22),Z1589,Z1589⟩,⟨(R u113 Z2519 113),Z6550,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,(R (R Z7368 u16 16) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7701 u94 94),(R u65 Z64 65)⟩,⟨Z1039,(R Z5012 u76 76),Z1039,Z1039⟩,⟨(R Z1884 u104 104),Z5667,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R (R Z2757 u22 22) u56 56),Z6821,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4078 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1278 u26 26),Z5256,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2175,Z5789,Z2175,Z2175⟩,⟨(R u90 Z2976 90),(R Z7000 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4384 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1435 u26 26),Z5367,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2329,(R Z6198 u94 94),Z2329,Z2329⟩,⟨Z3195,(R Z7304 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u90 Z924 90),Z4688,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1636,(R Z5483 u22 22),Z1636,Z1636⟩,⟨(R u113 Z2553 113),(R Z6626 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3439,(R Z7410 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R Z7778 u94 94),(R u65 Z116 65)⟩,⟨Z1124,(R Z5034 u76 76),Z1124,Z1124⟩,⟨(R u109 Z1931 109),Z5691,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2785,(R Z6851 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z354 8),Z4206,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1343 90),Z5282,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),Z5820,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3007 43),(R Z7056 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u78 Z702 78),Z4514,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1472,Z5390,Z1472,Z1472⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6362,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7324 u16 16),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4934 u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1673 u94 94),(R Z5524 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2605 113),Z6733,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3512,(R Z7459 u94 94),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7568,(R u1 Z12 1)⟩,⟨Z1005,(R (R Z4963 u22 22) u76 76),Z1005,Z1005⟩,⟨Z1778,(R Z5551 u87 87),Z1778,Z1778⟩,⟨Z2668,(R Z6775 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R Z190 u72 72),Z3830,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1154,Z5205,Z1154,Z1154⟩,⟨Z1996,Z5726,Z1996,Z1996⟩,⟨(R u120 Z2877 120),Z6896,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z459,Z4288,Z459,Z459⟩,⟨Z1387,(R Z5318 u22 22),Z1387,Z1387⟩,⟨(R u43 Z2249 43),Z5986,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3089,(R Z7136 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z767,Z4570,Z767,Z767⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5428 u22 22) u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2506 113),Z6478,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u120 Z3310 120),(R Z7354 u16 16),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7644,(R u1 Z36 1)⟩,⟨Z1027,(R Z4996 u76 76),Z1027,Z1027⟩,⟨Z1847,(R Z5578 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6801,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1209 8),(R Z5227 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z5758,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R u113 Z2937 113),Z6954,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4350 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,Z5352,Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7261 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4628,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,(R Z5462 u22 22),Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z6565 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3380,(R (R Z7382 u16 16) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7734 u94 94),(R u65 Z68 65)⟩,⟨(R Z1063 u22 22),(R Z5018 u76 76),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z1888 u104 104),Z5673,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2764 120),Z6829,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u8 Z303 8),(R Z4088 u76 76),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1284 90),Z5261,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2179,Z5794,Z2179,Z2179⟩,⟨Z2983,(R Z7006 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u45 Z634 45),(R Z4410 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1444,Z5373,Z1444,Z1444⟩,⟨(R u45 Z2334 45),(R Z6242 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u94 94),(R Z7309 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z936,Z4704,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5489 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6682,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3465,(R Z7425 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7788 u94 94),(R u65 Z126 65)⟩,⟨Z1131,(R Z5040 u76 76),Z1131,Z1131⟩,⟨(R u40 Z1955 40),Z5700,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2810 u56 56),(R (R Z6855 u64 64) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4220,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u90 Z1353 90),Z5287,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2228 107),Z5826,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R Z7063 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z715 78),Z4522,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1490,Z5395,Z1490,Z1490⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨(R u127 Z3293 127),(R (R Z7331 u16 16) u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z989,(R Z4940 u76 76),Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5529 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6739 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3522,Z7497,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R Z7587 u64 64),(R u65 Z21 65)⟩,⟨Z1009,(R (R Z4970 u76 76) u87 87),Z1009,Z1009⟩,⟨Z1782,(R Z5556 u87 87),Z1782,Z1782⟩,⟨(R u120 Z2672 120),Z6779,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨Z1158,(R Z5211 u22 22),Z1158,Z1158⟩,⟨(R (R Z2043 u104 104) u111 111),Z5733,(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6920 u16 16),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4314 u22 22) u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1394,(R Z5322 u22 22),Z1394,Z1394⟩,⟨(R u107 Z2269 107),(R Z5994 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3100,(R (R Z7144 u64 64) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z775 u111 111),Z4592,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1574,(R Z5446 u22 22),Z1574,Z1574⟩,⟨(R u113 Z2510 113),(R Z6498 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R Z7359 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R Z7653 u94 94),(R u1 Z40 1)⟩,⟨Z1031,(R Z5002 u76 76),Z1031,Z1031⟩,⟨(R u40 Z1856 40),Z5654,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u113 Z2720 113),Z6808,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R u120 Z1240 120),(R Z5233 u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5763,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2949,(R Z6973 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z558 107),(R Z4360 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,Z5356,Z1421,Z1421⟩,⟨(R u109 Z2317 109),Z6122,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R Z7294 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4642,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u127 Z1611 127),(R Z5468 u22 22),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2529 49),(R Z6582 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3412,(R (R Z7391 u16 16) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7740 u64 64) u94 94),Z88⟩,⟨Z1076,(R Z5023 u76 76),Z1076,Z1076⟩,⟨(R u45 Z1898 45),Z5678,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2772 120),Z6841,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z320,(R Z4100 u76 76),Z320,Z320⟩,⟨Z1293,Z5266,Z1293,Z1293⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨(R u90 Z2988 90),(R Z7021 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4478,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1452 90),Z5377,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2357 109),(R (R Z6289 u16 16) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u127 Z3241 127),(R Z7315 u16 16),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z958,(R (R Z4923 u76 76) u87 87),Z958,Z958⟩,⟨Z1658,(R Z5496 u22 22),Z1658,Z1658⟩,⟨(R u49 Z2576 49),(R Z6715 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R Z7443 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3800,(R (R Z7793 u64 64) u94 94),Z139⟩,⟨Z1140,(R Z5048 u76 76),Z1140,Z1140⟩,⟨Z1975,Z5710,Z1975,Z1975⟩,⟨(R u120 Z2816 120),(R Z6862 u64 64),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4234,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5295,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2233 107),Z5838,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7081 u64 64),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4534,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1507,Z5403,Z1507,Z1507⟩,⟨(R (R Z2483 u104 104) u111 111),(R Z6414 u94 94),(R (R Z2483 u104 104) u111 111),(R (R Z2483 u104 104) u111 111)⟩,⟨(R u127 Z3297 127),(R Z7335 u16 16),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z993,(R Z4946 u76 76),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5534 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2650 u56 56),Z6754,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3546,Z7504,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7601 u94 94),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4974 u76 76) u87 87),Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R Z5561 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),(R Z6784 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1162,(R Z5216 u22 22),Z1162,Z1162⟩,⟨(R Z2048 u111 111),Z5741,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u120 (R Z2891 u104 104) 120),(R Z6924 u16 16),(R u120 (R Z2891 u104 104) 120),(R u120 (R Z2891 u104 104) 120)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4328 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1403,(R Z5329 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2274 107),Z6046,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3104,(R Z7172 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z813,Z4600,Z813,Z813⟩,⟨Z1580,(R Z5451 u22 22),Z1580,Z1580⟩,⟨(R u113 Z2515 113),Z6526,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R (R Z7363 u16 16) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7659 u64 64) u94 94),(R u1 Z44 1)⟩,⟨Z1035,(R Z5006 u76 76),Z1035,Z1035⟩,⟨Z1877,Z5660,Z1877,Z1877⟩,⟨Z2734,Z6816,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4062 u22 22) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1254,Z5250,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5769,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2968 u26 26),(R Z6991 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4364 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1431,Z5361,Z1431,Z1431⟩,⟨(R u109 Z2325 109),Z6142,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3178,(R (R Z7298 u16 16) u94 94),Z3178,Z3178⟩⟩,⟨⟨(R u90 Z920 90),Z4664,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1625,(R Z5476 u22 22),Z1625,Z1625⟩,⟨(R u113 Z2549 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3432,Z7399,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7768 u64 64),(R u1 Z100 1)⟩,⟨(R Z1090 u87 87),(R Z5029 u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1918 109),Z5684,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2776 120),Z6846,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4112 u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1336 90),Z5272,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2213 43),Z5809,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2992 90),(R Z7033 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4494,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,Z5383,Z1466,Z1466⟩,⟨(R u109 Z2361 109),(R Z6314 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 Z3255 127),(R (R Z7319 u16 16) u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z971,(R Z4929 u76 76),Z971,Z971⟩,⟨Z1669,(R Z5506 u22 22),Z1669,Z1669⟩,⟨(R u49 Z2591 49),Z6723,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3498,(R Z7454 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3814,Z7798,(R u8 Z159 8)⟩,⟨(R Z1145 u94 94),(R Z5194 u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1988,Z5715,Z1988,Z1988⟩,⟨(R u127 Z2827 127),(R Z6880 u64 64),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4246,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1362,Z5301,Z1362,Z1362⟩,⟨(R u107 Z2240 107),Z5854,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3054,(R Z7098 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R Z746 u16 16),Z4548,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1514 u94 94),Z5415,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u120 Z3301 120),(R Z7340 u16 16),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z997,(R (R (R Z4952 u22 22) u76 76) u87 87),Z997,Z997⟩,⟨Z1746,(R Z5539 u87 87),Z1746,Z1746⟩,⟨(R u120 Z2660 120),(R Z6766 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3559,Z7526,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R Z7536 u94 94),(R u1 Z4 1)⟩,⟨Z1002,(R (R Z4959 u22 22) u76 76),Z1002,Z1002⟩,⟨Z1771,(R Z5545 u87 87),Z1771,Z1771⟩,⟨(R u120 Z2665 120),(R Z6771 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z183,Z3821,Z183,Z183⟩,⟨Z1151,Z5201,Z1151,Z1151⟩,⟨(R Z1993 u104 104),Z5722,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2871 120),Z6889,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4268,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5315 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2245 43),Z5915,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3076,(R Z7127 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z755,Z4564,Z755,Z755⟩,⟨Z1523,(R (R Z5424 u22 22) u87 87),Z1523,Z1523⟩,⟨(R u49 Z2499 49),Z6454,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u120 Z3307 120),(R Z7348 u16 16),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7633,(R u65 Z30 65)⟩,⟨Z1024,(R Z4993 u76 76),Z1024,Z1024⟩,⟨Z1840,(R Z5570 u87 87),Z1840,Z1840⟩,⟨(R u49 Z2700 49),Z6796,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R Z5224 u87 87),Z1201,Z1201⟩,⟨(R u40 (R u8 Z2056 8) 40),Z5754,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R u113 Z2921 113),(R Z6937 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4346 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,(R Z5335 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R Z6066 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3139 109),(R (R Z7187 u16 16) u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4616,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,(R Z5458 u22 22),Z1599,Z1599⟩,⟨(R u113 Z2521 113),Z6554,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,(R (R (R Z7369 u16 16) u64 64) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R Z7704 u64 64) u94 94),(R u65 Z65 65)⟩,⟨Z1040,(R Z5013 u76 76),Z1040,Z1040⟩,⟨(R Z1885 u104 104),Z5669,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2759 u22 22),Z6822,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4080 u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1279 u26 26),Z5258,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2176,Z5790,Z2176,Z2176⟩,⟨Z2978,(R Z7001 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z618,(R Z4396 u87 87),Z618,Z618⟩,⟨(R u90 Z1440 90),Z5368,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2330 45),Z6218,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3206 u94 94),(R (R Z7306 u16 16) u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u90 Z926 90),Z4698,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1647 u64 64),(R Z5485 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2554 113),Z6638,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7414 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R Z7779 u94 94),(R u65 Z117 65)⟩,⟨Z1125,(R Z5036 u76 76),Z1125,Z1125⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,⟨Z2787,(R Z6852 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z356 8),Z4208,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1347 90),Z5283,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2224 43),Z5821,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R Z7058 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z708 78),Z4516,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1473,Z5391,Z1473,Z1473⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6366 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7327 u16 16),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4935 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1674 u94 94),(R Z5525 u87 87),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2612 113),Z6734,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3517,(R (R Z7460 u64 64) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7569 u94 94),(R u1 Z18 1)⟩,⟨Z1006,(R (R Z4964 u22 22) u76 76),Z1006,Z1006⟩,⟨Z1779,(R Z5552 u87 87),Z1779,Z1779⟩,⟨Z2669,(R Z6776 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R Z191 u76 76),Z3843,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1155,Z5206,Z1155,Z1155⟩,⟨(R u40 Z2006 40),Z5727,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u120 Z2879 120),(R Z6900 u64 64),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z463,Z4294,Z463,Z463⟩,⟨Z1388,(R Z5319 u22 22),Z1388,Z1388⟩,⟨(R u43 Z2250 43),Z5989,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3091,(R Z7140 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z772 u111 111),Z4571,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5429 u22 22) u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2507 113),Z6486,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R Z7355 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7647,(R u1 Z37 1)⟩,⟨Z1028,(R Z4997 u76 76),Z1028,Z1028⟩,⟨(R u40 Z1849 40),(R Z5579 u87 87),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u113 Z2714 113),Z6804,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1218 8),(R Z5228 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z5759,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2942,(R Z6958 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),(R Z4351 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1418,Z5353,Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R Z6098 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7262 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4630,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1605 127),(R Z5464 u22 22),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2526 49),(R Z6566 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3394,(R Z7388 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7736 u94 94),(R u65 Z69 65)⟩,⟨(R Z1064 u22 22),(R Z5019 u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z1889 u104 104),Z5674,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2769,(R Z6838 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z308 8),(R Z4092 u76 76),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1286 90),Z5262,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,Z5796,Z2201,Z2201⟩,⟨Z2984,(R (R Z7008 u64 64) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4414 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1446,Z5374,Z1446,Z1446⟩,⟨(R u45 Z2335 45),(R Z6246 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3210 u94 94),(R Z7310 u16 16),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z941,Z4724,Z941,Z941⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5491 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6694,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3467,Z7426,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7790 u64 64) u94 94),(R u65 Z127 65)⟩,⟨Z1133,(R Z5042 u76 76),Z1133,Z1133⟩,⟨(R u40 Z1956 40),Z5705,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R (R Z2811 u56 56) u63 63),Z6856,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4224,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5289,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2229 107),Z5829,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R Z7065 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4524,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1492,Z5398,Z1492,Z1492⟩,⟨(R (R Z2458 u16 16) u64 64),Z6402,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3294 127),(R Z7332 u16 16),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z990,(R Z4941 u76 76),Z990,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5530 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2626,Z6740,Z2626,Z2626⟩,⟨Z3524,Z7501,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R Z7588 u94 94),(R u65 Z22 65)⟩,⟨Z1014,(R (R Z4971 u76 76) u87 87),Z1014,Z1014⟩,⟨Z1784,(R Z5557 u87 87),Z1784,Z1784⟩,⟨(R u120 Z2673 120),Z6780,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1159,(R Z5213 u22 22),Z1159,Z1159⟩,⟨(R (R Z2044 u104 104) u111 111),Z5735,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨(R u120 Z2888 120),(R Z6921 u16 16),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4322 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1395,(R Z5324 u22 22),Z1395,Z1395⟩,⟨(R u107 Z2270 107),Z6014,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3101,Z7150,Z3101,Z3101⟩⟩,⟨⟨(R Z776 u111 111),Z4594,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1575,(R Z5447 u22 22),Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z6506,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,(R Z7360 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R Z7655 u94 94),(R u1 Z41 1)⟩,⟨Z1032,(R Z5003 u76 76),Z1032,Z1032⟩,⟨Z1866,Z5655,Z1866,Z1866⟩,⟨(R u113 Z2725 113),(R Z6809 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u120 Z1242 120),Z5247,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5765,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2957,(R Z6981 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R Z559 u76 76),(R Z4361 u22 22),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1422,Z5357,Z1422,Z1422⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3165,(R Z7295 u16 16),Z3165,Z3165⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4644,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u127 Z1614 127),(R Z5473 u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2530 49),(R Z6586 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3415,(R (R Z7394 u16 16) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7747 u64 64),(R u1 Z89 1)⟩,⟨Z1077,(R Z5024 u76 76),Z1077,Z1077⟩,⟨(R u45 Z1904 45),Z5680,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2773 120),Z6843,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z341,(R Z4102 u76 76),Z341,Z341⟩,⟨Z1299,Z5268,Z1299,Z1299⟩,⟨Z2205,Z5802,Z2205,Z2205⟩,⟨Z2989,Z7027,Z2989,Z2989⟩⟩,⟨⟨(R u109 Z657 109),Z4484,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u90 Z1454 90),Z5379,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2358 109),(R (R Z6290 u16 16) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 Z3244 127),(R Z7316 u16 16),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z959,(R Z4925 u76 76),Z959,Z959⟩,⟨Z1659,(R Z5497 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2578 49),Z6719,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R Z7444 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R Z7794 u94 94),Z141⟩,⟨(R Z1142 u94 94),(R Z5049 u76 76),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1976,Z5711,Z1976,Z1976⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z6868 u64 64),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4235,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5296,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2234 107),Z5844,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7085,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4536,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1509,Z5405,Z1509,Z1509⟩,⟨(R Z2484 u111 111),Z6418,(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7336 u16 16),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z994,(R Z4947 u76 76),Z994,Z994⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5535 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2651 u56 56),(R Z6763 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3553,Z7507,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7602 u94 94),(R u65 Z26 65)⟩,⟨Z1020,(R (R Z4976 u76 76) u87 87),Z1020,Z1020⟩,⟨(R u107 Z1819 107),(R Z5563 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2687 49),Z6788,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R Z5217 u22 22),Z1163,Z1163⟩,⟨(R u40 Z2050 40),Z5744,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u120 (R Z2892 u104 104) 120),(R Z6927 u16 16),(R u120 (R Z2892 u104 104) 120),(R u120 (R Z2892 u104 104) 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4334 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,(R Z5330 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2276 107),Z6050,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3105,(R Z7174 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z819 78),Z4602,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1583,(R Z5452 u22 22),Z1583,Z1583⟩,⟨(R u113 Z2516 113),(R Z6530 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R (R Z7365 u16 16) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R Z7666 u64 64),(R u1 Z45 1)⟩,⟨Z1036,(R Z5007 u76 76),Z1036,Z1036⟩,⟨Z1878,Z5661,Z1878,Z1878⟩,⟨Z2742,(R Z6817 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z283,(R (R Z4064 u22 22) u76 76),Z283,Z283⟩,⟨Z1267,Z5252,Z1267,Z1267⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5774,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2971 u26 26),(R Z6992 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4376 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1432,Z5363,Z1432,Z1432⟩,⟨(R u109 Z2326 109),Z6162,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3179 u64 64),(R Z7300 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z921,Z4668,Z921,Z921⟩,⟨Z1626,(R Z5478 u22 22),Z1626,Z1626⟩,⟨(R u113 Z2550 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,Z7401,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7772 u94 94),(R u1 Z101 1)⟩,⟨(R Z1091 u87 87),(R Z5030 u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z5685,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2778,(R Z6847 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4194 u22 22),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1337 90),Z5278,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),Z5814,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2993,(R Z7053 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z664 109),Z4496,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1467,Z5385,Z1467,Z1467⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6350,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7320 u16 16),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨Z972,(R Z4930 u76 76),Z972,Z972⟩,⟨Z1670,(R Z5521 u87 87),Z1670,Z1670⟩,⟨(R u113 Z2602 113),Z6726,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3500,(R Z7456 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3816,(R Z7829 u64 64),(R u8 Z160 8)⟩,⟨(R Z1146 u94 94),Z5196,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1989,Z5717,Z1989,Z1989⟩,⟨(R u127 Z2830 127),Z6881,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4248,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,Z5304,Z1365,Z1365⟩,⟨(R (R u107 Z2241 107) u111 111),Z5855,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3067,(R Z7109 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1515 u94 94),(R (R Z5419 u22 22) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2491 49),Z6438,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3302,(R Z7341 u16 16),Z3302,Z3302⟩⟩,⟨⟨Z998,(R (R Z4954 u22 22) u76 76),Z998,Z998⟩,⟨Z1754,(R Z5540 u87 87),Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R Z6767 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3560,(R Z7530 u64 64),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R (R Z7538 u64 64) u94 94),(R u1 Z8 1)⟩,⟨Z1003,(R (R Z4960 u22 22) u76 76),Z1003,Z1003⟩,⟨Z1772,(R Z5546 u87 87),Z1772,Z1772⟩,⟨(R u120 Z2666 120),(R Z6772 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3823,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1152,Z5202,Z1152,Z1152⟩,⟨Z1994,Z5723,Z1994,Z1994⟩,⟨(R u120 Z2873 120),(R Z6892 u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4274,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z5316 u22 22),Z1384,Z1384⟩,⟨(R u43 Z2246 43),Z5978,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u64 64),(R Z7128 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z756,Z4568,Z756,Z756⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5425 u22 22) u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2502 49),(R Z6458 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u120 Z3308 120),(R (R Z7352 u16 16) u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7642 u64 64),(R u65 Z32 65)⟩,⟨Z1025,(R Z4994 u76 76),Z1025,Z1025⟩,⟨Z1841,(R Z5572 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2708 113),(R Z6797 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1206,(R Z5225 u87 87),Z1206,Z1206⟩,⟨(R u40 (R u8 Z2058 8) 40),Z5755,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨(R u113 Z2924 113),(R Z6945 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4348 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1411,(R Z5337 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6074,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3141 109),(R Z7193 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4624,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,(R Z5459 u22 22),Z1601,Z1601⟩,⟨(R u49 Z2523 49),Z6558,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3375,(R Z7375 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7711 u64 64),(R u65 Z66 65)⟩,⟨Z1041,(R Z5015 u76 76),Z1041,Z1041⟩,⟨(R Z1886 u104 104),Z5670,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R (R Z2760 u22 22) u56 56),Z6824,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z300,(R Z4084 u76 76),Z300,Z300⟩,⟨(R u90 Z1281 90),Z5259,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2177,Z5791,Z2177,Z2177⟩,⟨(R u90 Z2979 90),(R Z7004 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4402 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1441 90),Z5370,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2331 45),Z6226,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u94 94),(R Z7307 u16 16),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u90 Z927 90),Z4700,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5486 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6646,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,(R Z7422 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R (R Z7781 u64 64) u94 94),(R u65 Z118 65)⟩,⟨Z1127,(R Z5037 u76 76),Z1127,Z1127⟩,⟨Z1943,Z5696,Z1943,Z1943⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z6853 u94 94),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4210,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u90 Z1348 90),Z5285,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2225 43),Z5823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),(R (R Z7059 u16 16) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z710 78),Z4518,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1477,Z5392,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6374,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u127 Z3291 127),(R Z7329 u16 16),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z986,(R (R Z4937 u22 22) u76 76),Z986,Z986⟩,⟨(R Z1675 u94 94),(R Z5526 u87 87),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2614 113),Z6736,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,Z7489,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R Z7577 u64 64),(R u65 Z19 65)⟩,⟨Z1007,(R (R Z4967 u76 76) u87 87),Z1007,Z1007⟩,⟨Z1780,(R Z5553 u87 87),Z1780,Z1780⟩,⟨Z2670,(R Z6777 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3845,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1156,(R (R Z5208 u22 22) u87 87),Z1156,Z1156⟩,⟨Z2022,Z5729,Z2022,Z2022⟩,⟨(R u120 Z2881 120),Z6912,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z474,Z4296,Z474,Z474⟩,⟨Z1391,(R Z5320 u22 22),Z1391,Z1391⟩,⟨(R u43 Z2251 43),Z5990,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3096,(R Z7141 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z773 u111 111),Z4572,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1572,(R Z5443 u22 22),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z6490 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R Z7357 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7651 u64 64),(R u1 Z38 1)⟩,⟨Z1029,(R Z4999 u76 76),Z1029,Z1029⟩,⟨(R u40 Z1850 40),(R Z5584 u87 87),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u113 Z2718 113),(R Z6805 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z5230 u87 87),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z5761,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨Z2946,Z6966,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R Z4352 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,Z5354,Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),(R (R Z7264 u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4632,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1608 127),(R Z5465 u22 22),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2527 49),(R Z6567 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,(R Z7389 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7737 u94 94),(R u65 Z70 65)⟩,⟨(R Z1065 u22 22),(R Z5021 u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1890,Z5675,Z1890,Z1890⟩,⟨Z2770,(R Z6839 u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z309 8),(R Z4096 u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1287 90),Z5263,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2202,Z5797,Z2202,Z2202⟩,⟨(R u90 Z2985 90),Z7011,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4470,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1448,Z5375,Z1448,Z1448⟩,⟨(R u45 Z2337 45),(R Z6254 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 Z3238 127),(R (R Z7311 u16 16) u94 94),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨Z954,(R Z4921 u76 76),Z954,Z954⟩,⟨Z1656,(R Z5492 u22 22),Z1656,Z1656⟩,⟨Z2574,(R Z6698 u64 64),Z2574,Z2574⟩,⟨Z3488,Z7429,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R Z7791 u94 94),(R u65 Z128 65)⟩,⟨Z1134,(R Z5044 u76 76),Z1134,Z1134⟩,⟨(R u40 Z1959 40),Z5708,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6858,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u8 Z365 8),Z4228,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5290,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2230 107),Z5830,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7067 u16 16) u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4528,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1503,Z5400,Z1503,Z1503⟩,⟨Z2480,Z6406,Z2480,Z2480⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7333 u16 16),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z991,(R Z4942 u76 76),Z991,Z991⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5532 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2628,Z6743,Z2628,Z2628⟩,⟨Z3525,Z7502,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7596 u64 64),(R u65 Z23 65)⟩,⟨Z1016,(R (R Z4972 u76 76) u87 87),Z1016,Z1016⟩,⟨Z1807,(R Z5559 u87 87),Z1807,Z1807⟩,⟨Z2674,Z6781,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1160,(R Z5214 u22 22),Z1160,Z1160⟩,⟨(R (R Z2046 u104 104) u111 111),Z5736,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z6922 u16 16),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4324 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1397,(R Z5325 u22 22),Z1397,Z1397⟩,⟨(R u107 Z2271 107),Z6022,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,(R Z7151 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z806 78),Z4596,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1577,(R Z5448 u22 22),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z6514,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,(R (R Z7361 u16 16) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7656 u94 94),(R u1 Z42 1)⟩,⟨Z1033,(R Z5004 u76 76),Z1033,Z1033⟩,⟨Z1867,Z5657,Z1867,Z1867⟩,⟨(R u113 Z2726 113),Z6810,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4054 u76 76),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u120 Z1245 120),Z5248,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5766,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2958,Z6982,Z2958,Z2958⟩⟩,⟨⟨Z579,(R Z4362 u22 22),Z579,Z579⟩,⟨Z1423,Z5358,Z1423,Z1423⟩,⟨(R u109 Z2323 109),Z6130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3167,(R Z7296 u16 16),Z3167,Z3167⟩⟩,⟨⟨(R Z906 u22 22),Z4652,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u127 Z1617 127),(R Z5474 u22 22),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2531 49),(R Z6590 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3417,(R (R Z7396 u16 16) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7753 u64 64),(R u1 Z91 1)⟩,⟨Z1078,(R Z5026 u76 76),Z1078,Z1078⟩,⟨(R u45 Z1905 45),Z5681,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2774 120),Z6844,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z344,(R Z4104 u76 76),Z344,Z344⟩,⟨Z1306,Z5269,Z1306,Z1306⟩,⟨Z2206,Z5805,Z2206,Z2206⟩,⟨(R u90 Z2990 90),Z7028,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u109 Z659 109),Z4488,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1457,Z5380,Z1457,Z1457⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6291 u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 Z3246 127),(R Z7317 u16 16),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z960,(R Z4926 u76 76),Z960,Z960⟩,⟨Z1661,(R Z5500 u22 22),Z1661,Z1661⟩,⟨(R u49 Z2579 49),Z6721,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7448,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3811,(R (R Z7795 u64 64) u94 94),(R u8 Z146 8)⟩,⟨(R Z1143 u94 94),(R Z5054 u76 76),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1979,Z5712,Z1979,Z1979⟩,⟨(R u120 Z2819 120),Z6876,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4236,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨(R u107 Z2238 107),Z5845,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),(R Z7086 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4542,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1510,Z5409,Z1510,Z1510⟩,⟨(R (R Z2485 u104 104) u111 111),Z6422,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7338 u16 16),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z995,(R Z4949 u76 76),Z995,Z995⟩,⟨Z1731,(R Z5536 u87 87),Z1731,Z1731⟩,⟨Z2652,(R Z6764 u16 16),Z2652,Z2652⟩,⟨Z3555,(R Z7511 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z7604 u64 64) u94 94),(R u65 Z27 65)⟩,⟨Z1021,(R (R Z4977 u76 76) u87 87),Z1021,Z1021⟩,⟨(R u107 Z1827 107),(R Z5564 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z6792 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3862,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1164,(R Z5219 u22 22),Z1164,Z1164⟩,⟨(R u40 Z2051 40),Z5745,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2893,(R Z6929 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u90 Z505 90),(R Z4336 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1407,(R Z5331 u87 87),Z1407,Z1407⟩,⟨(R Z2294 u76 76),Z6054,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u45 Z3115 45),(R Z7176 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4604,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1584,(R Z5455 u22 22),Z1584,Z1584⟩,⟨(R u113 Z2517 113),(R Z6534 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R (R Z7366 u16 16) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7668,(R u65 Z62 65)⟩,⟨Z1037,(R Z5009 u76 76),Z1037,Z1037⟩,⟨Z1879,Z5663,Z1879,Z1879⟩,⟨Z2751,Z6819,Z2751,Z2751⟩⟩,⟨⟨(R u78 Z290 78),(R Z4074 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1275 u26 26),Z5253,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,Z5780,Z2155,Z2155⟩,⟨Z2973,Z6994,Z2973,Z2973⟩⟩,⟨⟨Z589,(R Z4378 u87 87),Z589,Z589⟩,⟨Z1433,Z5364,Z1433,Z1433⟩,⟨(R u109 Z2327 109),Z6182,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3181 u64 64),(R Z7302 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨Z1627,(R Z5479 u22 22),Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,(R Z7402 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R Z7775 u64 64) u94 94),(R u1 Z104 1)⟩,⟨(R Z1094 u87 87),(R Z5031 u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1925 109),Z5688,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2779,(R Z6848 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4196 u22 22),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1341 90),Z5279,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2217 43),Z5817,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,(R Z7054 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),Z4504,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1468,Z5387,Z1468,Z1468⟩,⟨(R u109 Z2363 109),Z6354,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7321 u16 16),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨Z982,(R Z4931 u76 76),Z982,Z982⟩,⟨Z1671,(R Z5522 u87 87),Z1671,Z1671⟩,⟨(R u113 Z2603 113),(R Z6730 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3501,(R Z7457 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,⟨(R Z1147 u94 94),Z5197,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1990 u104 104),Z5718,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2867 120),(R Z6883 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4254 u22 22),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1371,Z5305,Z1371,Z1371⟩,⟨Z2242,Z5860,Z2242,Z2242⟩,⟨(R Z3073 u64 64),Z7110,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4558,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5420 u22 22) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u120 Z3304 120),(R (R Z7342 u16 16) u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z999,(R (R Z4955 u22 22) u76 76),Z999,Z999⟩,⟨Z1755,(R Z5542 u87 87),Z1755,Z1755⟩,⟨Z2662,(R Z6768 u16 16),Z2662,Z2662⟩,⟨Z3561,(R Z7531 u94 94),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R Z7560 u64 64),(R u1 Z9 1)⟩,⟨Z1004,(R (R Z4961 u22 22) u76 76),Z1004,Z1004⟩,⟨Z1774,(R Z5548 u87 87),Z1774,Z1774⟩,⟨(R u120 Z2667 120),(R Z6774 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3825,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1153,Z5203,Z1153,Z1153⟩,⟨(R Z1995 u104 104),Z5725,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2875 120),Z6893,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z455,Z4282,Z455,Z455⟩,⟨Z1385,(R Z5317 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2248 43),Z5982,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3078 u64 64),Z7129,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z758,Z4569,Z758,Z758⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5426 u22 22) u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u49 Z2505 49),Z6466,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3309,(R (R Z7353 u16 16) u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7643 u94 94),(R u65 Z34 65)⟩,⟨Z1026,(R Z4995 u76 76),Z1026,Z1026⟩,⟨(R u40 Z1843 40),(R Z5575 u87 87),(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨(R u113 Z2712 113),Z6798,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1207 8),(R Z5226 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 Z2060 40),Z5756,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u113 Z2928 113),(R Z6950 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4349 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R Z5338 u87 87),Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z6086,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7258 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4626,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1602 127),(R Z5461 u22 22),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2524 49),Z6562,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R Z7376 u16 16) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7733 u94 94),(R u65 Z67 65)⟩,⟨Z1042,(R Z5016 u76 76),Z1042,Z1042⟩,⟨Z1887,Z5672,Z1887,Z1887⟩,⟨(R u120 Z2762 120),(R Z6828 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4086 u76 76),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1283 90),Z5260,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2178,Z5793,Z2178,Z2178⟩,⟨(R u90 Z2982 90),(R Z7005 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4404 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1443 90),Z5371,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2332 45),(R Z6238 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u94 94),(R Z7308 u16 16),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z932,Z4702,Z932,Z932⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5488 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6674,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,Z7424,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7787 u94 94),(R u65 Z125 65)⟩,⟨Z1128,(R Z5039 u76 76),Z1128,Z1128⟩,⟨Z1949,Z5699,Z1949,Z1949⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z6854 u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u8 Z359 8),Z4216,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1349 90),Z5286,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2226 107),Z5825,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7060 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u78 Z712 78),Z4520,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1489,Z5394,Z1489,Z1489⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6386,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7330 u16 16),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4938 u76 76) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1677 u94 94),(R Z5527 u87 87),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2616 113),Z6738,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R Z7492 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,Z7583,(R u65 Z20 65)⟩,⟨Z1008,(R (R Z4968 u76 76) u87 87),Z1008,Z1008⟩,⟨Z1781,(R Z5554 u87 87),Z1781,Z1781⟩,⟨(R u120 Z2671 120),(R (R Z6778 u16 16) u64 64),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3847,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1157,(R Z5210 u22 22),Z1157,Z1157⟩,⟨Z2038,Z5730,Z2038,Z2038⟩,⟨(R u120 Z2884 120),(R Z6918 u16 16),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4308,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1392,(R Z5321 u22 22),Z1392,Z1392⟩,⟨(R u43 Z2252 43),Z5991,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3099,(R Z7142 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z774 u111 111),Z4584,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1573,(R Z5445 u22 22),Z1573,Z1573⟩,⟨(R u113 Z2509 113),Z6494,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R Z7358 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7652 u94 94),(R u1 Z39 1)⟩,⟨Z1030,(R Z5000 u76 76),Z1030,Z1030⟩,⟨Z1853,Z5653,Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z6806,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1238,(R Z5232 u87 87),Z1238,Z1238⟩,⟨Z2102,Z5762,Z2102,Z2102⟩,⟨Z2947,(R Z6970 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z557 107),(R Z4358 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1420,Z5355,Z1420,Z1420⟩,⟨(R u109 Z2316 109),Z6118,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),(R Z7293 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨Z1610,(R Z5466 u22 22),Z1610,Z1610⟩,⟨(R u49 Z2528 49),(R Z6574 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3399,(R Z7390 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R Z7738 u94 94),(R u65 Z71 65)⟩,⟨(R Z1067 u22 22),(R Z5022 u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1892 45),Z5677,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2771 120),Z6840,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4098 u76 76),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1290 90),Z5265,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2203,Z5799,Z2203,Z2203⟩,⟨(R u90 Z2987 90),(R Z7015 u64 64),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4472,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1450 90),Z5376,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2356 109),(R (R Z6258 u16 16) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3239 127),(R Z7313 u16 16),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z957,(R (R Z4922 u22 22) u76 76),Z957,Z957⟩,⟨Z1657,(R Z5494 u22 22),Z1657,Z1657⟩,⟨Z2575,Z6713,Z2575,Z2575⟩,⟨Z3489,(R Z7433 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R Z7792 u94 94),(R u65 Z130 65)⟩,⟨Z1137,(R Z5045 u76 76),Z1137,Z1137⟩,⟨Z1962,Z5709,Z1962,Z1962⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6861,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4233,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5293,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2232 107),Z5835,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R Z7073 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4532,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1506,Z5401,Z1506,Z1506⟩,⟨(R (R Z2482 u104 104) u111 111),Z6410,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨(R u127 Z3296 127),(R (R Z7334 u16 16) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z992,(R Z4944 u76 76),Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5533 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z6747 u64 64),Z2648,Z2648⟩,⟨Z3545,(R Z7503 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7600 u94 94),(R u65 Z24 65)⟩,⟨Z1017,(R (R Z4973 u76 76) u87 87),Z1017,Z1017⟩,⟨(R u107 Z1815 107),(R Z5560 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2678,Z6783,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1161,(R Z5215 u22 22),Z1161,Z1161⟩,⟨(R (R Z2047 u104 104) u111 111),Z5738,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨(R u120 (R Z2890 u104 104) 120),(R (R Z6923 u16 16) u94 94),(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4326 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1400,(R Z5328 u87 87),Z1400,Z1400⟩,⟨(R u107 Z2273 107),(R Z6026 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3103,(R Z7171 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z807 78),Z4598,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1578,(R Z5449 u22 22),Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z6518,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,(R (R Z7362 u16 16) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R Z7657 u94 94),(R u1 Z43 1)⟩,⟨Z1034,(R Z5005 u76 76),Z1034,Z1034⟩,⟨Z1873,Z5658,Z1873,Z1873⟩,⟨Z2731,Z6811,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z281 78),(R Z4056 u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5249,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5768,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2960,Z6987,Z2960,Z2960⟩⟩,⟨⟨(R Z586 u16 16),(R Z4363 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,Z5360,Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R Z6134 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,(R Z7297 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4656,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z1619 u87 87),(R Z5475 u22 22),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2532 49),(R Z6594 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3418,(R (R Z7397 u16 16) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7762 u64 64),(R u1 Z92 1)⟩,⟨(R Z1089 u87 87),(R Z5027 u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1913,Z5682,Z1913,Z1913⟩,⟨(R u120 Z2775 120),Z6845,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4110 u76 76),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1335 90),Z5270,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2211 43),Z5808,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u90 Z2991 90),Z7029,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 Z660 109),Z4492,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1464 u76 76),Z5382,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2360 109),Z6298,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 Z3252 127),(R Z7318 u16 16),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z970,(R Z4928 u76 76),Z970,Z970⟩,⟨Z1668,(R Z5501 u22 22),Z1668,Z1668⟩,⟨(R u49 Z2588 49),(R Z6722 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,(R Z7453 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3813,(R (R Z7796 u64 64) u94 94),(R u8 Z158 8)⟩,⟨Z1144,(R Z5193 u22 22),Z1144,Z1144⟩,⟨Z1986,Z5714,Z1986,Z1986⟩,⟨(R u127 (R u120 Z2821 120) 127),(R Z6877 u64 64),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z406,Z4244,Z406,Z406⟩,⟨Z1361,Z5300,Z1361,Z1361⟩,⟨(R u107 Z2239 107),Z5850,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3052,(R Z7094 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R Z1513 u94 94),Z5410,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2486 u104 104) u111 111),Z6430,(R (R Z2486 u104 104) u111 111),(R (R Z2486 u104 104) u111 111)⟩,⟨(R u127 Z3300 127),(R Z7339 u16 16),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z996,(R Z4950 u76 76),Z996,Z996⟩,⟨Z1742,(R Z5537 u87 87),Z1742,Z1742⟩,⟨(R u120 Z2659 120),(R Z6765 u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3557,(R Z7522 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R Z7611 u64 64),(R u65 Z28 65)⟩,⟨Z1022,(R Z4991 u76 76),Z1022,Z1022⟩,⟨(R u107 Z1828 107),(R Z5567 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z6793,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1166,(R Z5220 u22 22),Z1166,Z1166⟩,⟨(R u40 (R u8 Z2053 8) 40),Z5750,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R u49 Z2902 49),(R Z6930 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,(R Z4338 u22 22),Z512,Z512⟩,⟨Z1408,(R Z5332 u87 87),Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6058,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7179 u16 16) u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4612,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R Z5456 u22 22),Z1586,Z1586⟩,⟨(R u113 Z2518 113),Z6542,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R (R Z7367 u16 16) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R Z7686 u64 64),(R u65 Z63 65)⟩,⟨Z1038,(R Z5010 u76 76),Z1038,Z1038⟩,⟨Z1883,Z5664,Z1883,Z1883⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z6820 u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4076 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1276 u26 26),Z5255,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2172,Z5781,Z2172,Z2172⟩,⟨Z2975,Z6996,Z2975,Z2975⟩⟩,⟨⟨(R Z590 u16 16),(R Z4380 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1434 u26 26),Z5365,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6186,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3182 u64 64),(R Z7303 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),Z4684,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1630,(R Z5481 u22 22),Z1630,Z1630⟩,⟨(R u113 Z2552 113),(R Z6625 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3437,Z7406,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R Z7777 u94 94),(R u65 Z115 65)⟩,⟨Z1122,(R Z5033 u76 76),Z1122,Z1122⟩,⟨(R u109 Z1930 109),Z5690,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2780,(R Z6849 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4200 u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1342 90),Z5280,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2218 43),Z5818,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3002 43),(R Z7055 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z699 78),Z4508,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1471,Z5388,Z1471,Z1471⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6358,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R Z7323 u16 16) u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R Z983 u87 87),(R Z4932 u76 76),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1672 u94 94),(R Z5523 u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2604 113),(R Z6732 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,(R Z7458 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z165,Z3818,Z165,Z165⟩,⟨Z1149,Z5199,Z1149,Z1149⟩,⟨(R Z1991 u104 104),Z5719,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2868 120),(R Z6885 u16 16),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4256 u22 22),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1381,Z5310,Z1381,Z1381⟩,⟨(R u43 Z2243 43),Z5866,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3074 u64 64),(R Z7117 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4560,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5422 u22 22) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2495 49),(R Z6446 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u120 Z3305 120),(R (R Z7344 u16 16) u94 94),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z1000,(R (R Z4957 u22 22) u76 76),Z1000,Z1000⟩,⟨Z1756,(R Z5543 u87 87),Z1756,Z1756⟩,⟨Z2663,(R Z6769 u16 16),Z2663,Z2663⟩,⟨Z3572,(R Z7534 u94 94),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36075 ok36075)
