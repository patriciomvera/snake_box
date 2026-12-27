import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s35130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 1153029269497610302) (lf 57349)) (node (lf 15637880999) (lf 1117009263874179088) (lf 15637880999) (lf 15637880999)) (node (lf 13893214411) (lf 9150666041026793046100) (lf 13893214411) (lf 13893214411)) (node (lf 13503584177088541573222) (lf 7231889365801174908940) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10268778629) (lf 927848735823216664) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176731369614) (lf 819741997492781086) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 134704738771141) (lf 127557510103144) (lf 134704738771141) (lf 134704738771141)) (node (lf 2040053) (lf 738671706776043540) (lf 2040053) (lf 2040053))) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515703) (lf 9150485880549023481910) (lf 1515703) (lf 1515703)) (node (lf 1126021966727823514) (lf 140751649783858) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 141304358985975) (lf 1071984265401319528) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10805747853) (lf 927825091356721168) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744801) (lf 9150503900445091135552) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047274535) (lf 6493992579054663139336) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1098971775351881770) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 819738698957897752) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 950367282642059272) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 828739301277106188) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 954870333990141982) (lf 11476885643) (lf 11476885643)) (node (lf 63225878437907) (lf 7379562407478526738462) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777815) (lf 140751649669156) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 855774099891798052) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910023) (lf 927851487487967304) (lf 1677910023) (lf 1677910023)) (node (lf 16711688377) (lf 9371954895824997842998) (lf 16711688377) (lf 16711688377)) (node (lf 123709958062240) (lf 129749620613180) (lf 123709958062240) (lf 123709958062240)) (node (lf 141304358904033) (lf 7010555471708161441828) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191075032088930599054) (lf 1144001175226662928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1153018270757289992) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375405) (lf 855780690384879664) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 89620801110032) (lf 11074117765) (lf 11074117765)) (node (lf 7315267621) (lf 7379562404179991855128) (lf 7315267621) (lf 7315267621)) (node (lf 5302231113) (lf 950360685840629772) (lf 5302231113) (lf 5302231113)) (node (lf 141303419363565) (lf 792721504877281294) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961593097067841052682) (lf 954863187500105782) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443187349) (lf 9150503881753393463326) (lf 16443187349) (lf 16443187349)) (node (lf 6510288969) (lf 116009885728810) (lf 6510288969) (lf 6510288969)) (node (lf 141303956283609) (lf 1098971778305130538) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1253401) (lf 1008918479804039244) (lf 1253401) (lf 1253401)) (node (lf 69823350956087) (lf 1117002666804314170) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 1098994320709419076) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 8560172045895129923620) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 123151745237008) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 9150593976835685220424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145161) (lf 1153029265873731592) (lf 16175145161) (lf 16175145161)) (node (lf 3375425) (lf 1153049059767681072) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 123158389325840) (lf 13355835527) (lf 13355835527)) (node (lf 12819243151) (lf 8855355973274968883224) (lf 12819243151) (lf 12819243151)) (node (lf 7584096329) (lf 950367283447365652) (lf 7584096329) (lf 7584096329)) (node (lf 16577896691) (lf 828740400788733966) (lf 16577896691) (lf 16577896691))) (node (node (lf 3288473615) (lf 123151745237027) (lf 3288473615) (lf 3288473615)) (node (lf 135802505322675) (lf 1008906378532044854) (lf 135802505322675) (lf 135802505322675)) (node (lf 9150593986187708924056) (lf 950363986791481392) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114816747) (lf 882806692772347960) (lf 17114816747) (lf 17114816747))) (node (node (lf 7969822190145161576596) (lf 1080987068958376032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1144019871287656606) (lf 1080987063388209210) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 6789194546121779052586) (lf 3244303) (lf 3244303))) (node (node (lf 1499303) (lf 1080973869248479248) (lf 1499303) (lf 1499303)) (node (lf 4899528713) (lf 9371954907919625748556) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 1062937482385784844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 1044939574134423612) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 8781713133058793504830) (lf 1106053)) (node (lf 12416491657) (lf 1144037459110920208) (lf 12416491657) (lf 12416491657)) (node (lf 13893197963) (lf 9372063005305799114848) (lf 13893197963) (lf 13893197963)) (node (lf 140203907735787) (lf 9002776796880513089548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 900803497552822404) (lf 1080953530968047640) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477585) (lf 7822239229252087496734) (lf 4362477585) (lf 4362477585)) (node (lf 1098997070630109332) (lf 17181696160) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007253) (lf 1153014973027663892) (lf 2007253) (lf 2007253))) (node (node (lf 1220755) (lf 1008911876090232867) (lf 1220755) (lf 1220755)) (node (lf 106115288719513) (lf 8855355989767643299894) (lf 106115288719513) (lf 106115288719513)) (node (lf 794719) (lf 950367285863284792) (lf 794719) (lf 794719)) (node (lf 141304358887615) (lf 6272640672762163413028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10335977612) (lf 1116976278524854288) (lf 10335977612) (lf 10335977612)) (node (lf 141300197630113) (lf 8855365002464456196160) (lf 141300197630113) (lf 141300197630113)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1153029268155433002) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 3288686629) (lf 7822239225953552613400) (lf 3288686629) (lf 3288686629)) (node (lf 1062962225558880396) (lf 140751649439752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 882782497342455820) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 1080971123556745246) (lf 5167521805) (lf 5167521805)) (node (lf 11289920815357025861650) (lf 9150449838557864919070) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827015) (lf 950360687585460262) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 792724804620124198) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 1008916278633300040) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 918839882200645690) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 134154579509308) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 801730897652367396) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140077751713934) (lf 918834384642424848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 8855355999663247949896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605860028488) (lf 8560117987306438590472) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3162419) (lf 1071953475719888944) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221798021) (lf 3892600848) (lf 13221798021) (lf 13221798021)) (node (lf 4093943821) (lf 8855301930079440338968) (lf 4093943821) (lf 4093943821)) (node (lf 6510207049) (lf 1004407179904008204) (lf 6510207049) (lf 6510207049)) (node (lf 141303419363505) (lf 1062937482520002574) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124955787) (lf 1080963977066709046) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152768077972) (lf 8855392005370522796062) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973286937) (lf 950367284923760682) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 96767761154096) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028832560988180) (lf 1008919577168183374) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 1008918473160097850) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925315) (lf 140753059340392) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1153051257985663012) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 900825483422728208) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 9372062992111659581512) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 6493893502061884063756) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 1153052358302613552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133315338247) (lf 136352529055760) (lf 40133315338247) (lf 40133315338247)) (node (lf 11476983951) (lf 8855364980474223640600) (lf 11476983951) (lf 11476983951)) (node (lf 12396716463577138528272) (lf 116009483894820) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16846315699) (lf 1062927584633257998) (lf 16846315699) (lf 16846315699))) (node (node (lf 3288473609) (lf 131948912001059) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 1044957720908464176) (lf 1007699) (lf 1007699)) (node (lf 17248985325) (lf 107762877497404) (lf 17248985325) (lf 17248985325))) (node (node (lf 1269787) (lf 1117024662070427760) (lf 1269787) (lf 1269787)) (node (lf 35738356228145) (lf 1144046255204073530) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443580645) (lf 6493893499862860808200) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 8560081977201117233194) (lf 3195157) (lf 3195157))) (node (node (lf 15503646887) (lf 954875276826345488) (lf 15503646887) (lf 15503646887)) (node (lf 7047028745) (lf 8265096221399022469198) (lf 7047028745) (lf 7047028745)) (node (lf 16175177963) (lf 738667308729532428) (lf 16175177963) (lf 16175177963)) (node (lf 3490139) (lf 1062957271447273532) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 15637881009) (lf 711652307900809240) (lf 15637881009) (lf 15637881009)) (node (lf 6241755205) (lf 950350789967396872) (lf 6241755205) (lf 6241755205)) (node (lf 16175194343) (lf 7010555458514021908492) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 1144021517937393688) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154960) (lf 9371765731446508404766) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 679959) (lf 1004399484933111844) (lf 679959) (lf 679959)) (node (lf 8523800691) (lf 1153022669609173012) (lf 8523800691) (lf 8523800691))) (node (node (lf 14295441557) (lf 1080969474624847936) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297241) (lf 8855364996966898057270) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 140751649833016) (lf 1843423) (lf 1843423)) (node (lf 9445881518900173848766) (lf 6789167521225479897124) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777399830) (lf 864777994168942608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231053472) (lf 8855392024062220468288) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911047) (lf 6789167505832317108232) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9003074050948594499626) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 4093992997) (lf 9371765728147973521432) (lf 4093992997) (lf 4093992997)) (node (lf 7449731087) (lf 950350790235832332) (lf 7449731087) (lf 7449731087)) (node (lf 7584211049) (lf 1098955282677465100) (lf 7584211049) (lf 7584211049))) (node (node (lf 112159649513604) (lf 100066497347638) (lf 112159649513604) (lf 112159649513604)) (node (lf 1089971177395601554) (lf 8265042151815214858270) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 1062965521677123622) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164280) (lf 792727003643379754) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893319) (lf 1080973874818842696) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 1080969471201902650) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 17181696060) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 882795691481989156) (lf 17248821441) (lf 17248821441))) (node (node (lf 123705863954585) (lf 1080963973643681808) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 8265069196502723313736) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835915977) (lf 1044909887320457224) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506487) (lf 8707718983484380266544) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617368583) (lf 107215269134352) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973654683660) (lf 7822320290746845429784) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 6510206993) (lf 116008006680590) (lf 6510206993) (lf 6510206993)) (node (lf 1153054011731837160) (lf 747675607495917582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 107215269134394) (lf 13892706439) (lf 13892706439)) (node (lf 34638441930803) (lf 9371954882630858309662) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885013) (lf 1098994318964588586) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1062946279820984368) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929289) (lf 1144027568137027662) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117047) (lf 954876376337989690) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 140753462091886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 6567833615037838524454) (lf 3211529) (lf 3211529))) (node (node (lf 1315106069256880132) (lf 1008911876090232848) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15503794375) (lf 9150512914241415659596) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 1152999579327774732) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 1153049059901898802) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 139651063988240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040419471) (lf 9150539907251877609496) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 116010289201200) (lf 1728707) (lf 1728707)) (node (lf 1675405039932162148) (lf 8781695092272004923406) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10403094675) (lf 136350381572154) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 8265006136212335362102) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1098994319367241776) (lf 2056415) (lf 2056415)) (node (lf 16779215084) (lf 134151156957244) (lf 16779215084) (lf 16779215084))) (node (node (lf 1302683) (lf 1144050655733727352) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 8265042170506912530496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 765699906710355976) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 828755793951522858) (lf 3277079) (lf 3277079))) (node (node (lf 127005875298439) (lf 1144026463994478608) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044953874296258756) (lf 8855446074954330406990) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823949) (lf 8707601870102859120652) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440993) (lf 1071984262045827132) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 1044931881714614408) (lf 7822131139562495524888) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 59928551661581) (lf 950360685572194312) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485263) (lf 8781442889593360089100) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624254603) (lf 878307491057238046) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 954849988058759198) (lf 16174817457) (lf 16174817457)) (node (lf 1777875) (lf 950363985986175012) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 765702107344224292) (lf 16712130791) (lf 16712130791))) (node (node (lf 1745045) (lf 1144019869408149568) (lf 1745045) (lf 1745045)) (node (lf 1515673) (lf 9150539923744552026166) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 116011630624828) (lf 1843297) (lf 1843297)) (node (lf 17249067233) (lf 8707628904894762926116) (lf 17249067233) (lf 17249067233))) (node (node (lf 88521357615247) (lf 954849988058529808) (lf 88521357615247) (lf 88521357615247)) (node (lf 581699) (lf 9150593972437638709312) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 792708305234821128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 828759092486406192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 7315365931) (lf 1008889885857628184) (lf 7315365931) (lf 7315365931)) (node (lf 999912930287337614) (lf 950356287794053132) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695729) (lf 1153029266142167052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43432789811215) (lf 900827140072210486) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443138213) (lf 7600977379558972555294) (lf 16443138213) (lf 16443138213)) (node (lf 6510288981) (lf 1004399485335765034) (lf 6510288981) (lf 6510288981)) (node (lf 13872496542763149099064) (lf 882798996190953514) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 927851479636181050) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 1071979319612260414) (lf 1990885) (lf 1990885)) (node (lf 141303419248833) (lf 1098968476816998436) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15101075617) (lf 109955995090960) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 8265096218100487585864) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016101) (lf 140746615652360) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 8707746005082144538672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 113262784528400) (lf 11208302727) (lf 11208302727)) (node (lf 16040468651) (lf 9371846792941266337816) (lf 16040468651) (lf 16040468651)) (node (lf 5167980561) (lf 950352989795991572) (lf 5167980561) (lf 5167980561)) (node (lf 1153054011731804336) (lf 6789194530728616263694) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 26939175854093) (lf 109964249595962) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104703966975552176150) (lf 900819985864540214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 950360688256548912) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 97867272781874) (lf 2089211) (lf 2089211))) (node (node (lf 119307817394313) (lf 1117009268907638868) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292319) (lf 1144027563506122810) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 6272523563778688778248) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1071947978161750054) (lf 3178765) (lf 3178765))) (node (node (lf 1324087979878400006) (lf 918844280247222288) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15503777927) (lf 9150539935839179931724) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 738678309214519308) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 140749836877880) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143287027277828) (lf 107212584730648) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040583311) (lf 9371954879332323426328) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 14161281084) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 792721505279934484) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 7600959378354602573878) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728667) (lf 116010422599730) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 1071961175657136190) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579275) (lf 83566776221712) (lf 10671579275) (lf 10671579275)) (node (lf 106115691389089) (lf 7600977398250670227520) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369543845) (lf 1062937482117349384) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 882798990016872490) (lf 3490073) (lf 3490073))) (node (node (lf 15637733541) (lf 1117005965339246608) (lf 15637733541) (lf 15637733541)) (node (lf 1044953874296258696) (lf 9372062995410194464846) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 6494019602851450667020) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 140753326932028) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 8707908142365311565886) (lf 90117)) (node (lf 12416589989) (lf 1144030862041055248) (lf 12416589989) (lf 12416589989)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 13503521126143666995278) (lf 8560054939110678544396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 110511187370117) (lf 1008895936929988632) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731336846) (lf 7084369466302363254814) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134704470204565) (lf 129756533358700) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 6494019607249497178132) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243039678253408260) (lf 927848738507571264) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 9371846809433940754486) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 116010825252920) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 140753058922600) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 87971266199692) (lf 954846689523597328) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115288670369) (lf 9371864829330008408128) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 738665109706276872) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 140748897353770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 7379517368183718068248) (lf 3959775243) (lf 3959775243)) (node (lf 129756131049668) (lf 1044951121154342920) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911055) (lf 8707691942095406694412) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 1008895937332641822) (lf 13624500363) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 7527136360068471586846) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728711) (lf 140752454975524) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 1062939682751217700) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691192343) (lf 954873083104755784) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 9150666024534118629430) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564909216) (lf 129757338239036) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304358904001) (lf 8560081973902582349860) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8191210140627843104918) (lf 100059450884112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7600977402648716738632) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 801715504489578504) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178801) (lf 882802288551755824) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 107212987154448) (lf 13221601413) (lf 13221601413)) (node (lf 4094042125) (lf 7527136356769936703512) (lf 4094042125) (lf 4094042125)) (node (lf 6510207053) (lf 116007872462860) (lf 6510207053) (lf 6510207053)) (node (lf 132507192107185) (lf 828750301896310798) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961593097067841052678) (lf 954870335600754742) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16443023509) (lf 9371864810638310735902) (lf 16443023509) (lf 16443023509)) (node (lf 8120967257) (lf 122606955495466) (lf 8120967257) (lf 8120967257)) (node (lf 141303956283577) (lf 140748898172970) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759301653) (lf 1117004870861127756) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956063) (lf 1144024264971190330) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 140751649931332) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 1153029267752779812) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 131948912001040) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 9371954905720602493000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 1153049057083326472) (lf 16712016073) (lf 16712016073)) (node (lf 3440961) (lf 8781713125362212110384) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 131952334995472) (lf 13356032135) (lf 13356032135)) (node (lf 16040583345) (lf 9150503878454858579992) (lf 16040583345) (lf 16040583345)) (node (lf 6510157841) (lf 1044951121959649300) (lf 6510157841) (lf 6510157841)) (node (lf 16846332147) (lf 855761998687207438) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 123156241842234) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 1080963973643714614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1004407182319927344) (lf 761939) (lf 761939)) (node (lf 17249034485) (lf 1062950677867495480) (lf 17249034485) (lf 17249034485))) (node (node (lf 7969822186296669536392) (lf 1117015865977405536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 1117015860944044090) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 8707493781512778776584) (lf 7852564517) (lf 7852564517)) (node (lf 3293455) (lf 792726996932493354) (lf 3293455) (lf 3293455))) (node (node (lf 1368199) (lf 1117002666804314128) (lf 1368199) (lf 1368199)) (node (lf 7047028805) (lf 9150666036628746534988) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 6272631652368769122316) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 1062953972912341052) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1153051259730493502) (lf 1138821)) (node (lf 15637880997) (lf 1117024657037197328) (lf 15637880997) (lf 15637880997)) (node (lf 8634004080183119200394) (lf 9372063014101892137072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 1153014972490792972) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 1080947480969371672) (lf 1138699) (lf 1138699)) (node (lf 7583834161) (lf 8264961087021922041886) (lf 7583834161) (lf 7583834161)) (node (lf 1098995421161226388) (lf 950352990869733412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 792714902304587796) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 136902151184567) (lf 9371864823832450269238) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1044951124375568440) (lf 778319) (lf 778319)) (node (lf 9445881521099734106334) (lf 747687702123823140) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10738630796) (lf 1143997876691730448) (lf 10738630796) (lf 10738630796)) (node (lf 869299194036617376) (lf 9150512907644345892928) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257863) (lf 1153011673687425032) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 8707908131370195288106) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 4094042155) (lf 8264961083723387158552) (lf 4094042155) (lf 4094042155)) (node (lf 129756131000460) (lf 122606285062156) (lf 129756131000460) (lf 129756131000460)) (node (lf 62129856946281) (lf 1044912086343712780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797105876965343236) (lf 1116982328389730334) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 9371810767442782191646) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 116009617293350) (lf 2023647) (lf 2023647)) (node (lf 66528306077753) (lf 91270203015206) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84022336846697872777953286) (lf 1008916274136809539) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064487963) (lf 927847081589604410) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 17180549180) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 828752495416639524) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805829785) (lf 927841584031383568) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 8707691939896383438856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 1098975073886765104) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1105927) (lf 10939219984) (lf 1105927) (lf 1105927)) (node (lf 7315365925) (lf 9150449835259330035736) (lf 7315365925) (lf 7315365925)) (node (lf 7583948873) (lf 1062965519932293132) (lf 7583948873) (lf 7583948873)) (node (lf 141303419347177) (lf 6272631653468280750094) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 1080971125167358006) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 9150539910550412492830) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901657) (lf 1044951123436044330) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 855780696961564720) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84628054252196339615170568) (lf 1008919579315667022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216672799) (lf 1080976068271767610) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 140753059438696) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 6494019617145101828134) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 918839882200645648) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 7822347340931912024140) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 6789041407241773760524) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 1153055656837546032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 139646432731152) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040419495) (lf 9150512885654113337368) (lf 16040419495) (lf 16040419495)) (node (lf 12396716473472743178256) (lf 122606553661476) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 9224480056519836713138) (lf 1071934784022216718) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 131952334995514) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 7527136373262611120182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 1062965522348212272) (lf 679963) (lf 679963)) (node (lf 140754267570412) (lf 127554087092284) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 2080595987) (lf 1144046255204073507) (lf 2080595987) (lf 2080595987)) (node (lf 35738222010417) (lf 7527172407557188288576) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241477) (lf 639585917903945736) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8707655929791062081578) (lf 3277077) (lf 3277077))) (node (node (lf 15503515783) (lf 1008918473160097808) (lf 15503515783) (lf 15503515783)) (node (lf 110514274869385) (lf 8855392031758801862734) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 7010501415318493364236) (lf 132507057873101) (lf 132507057873101)) (node (lf 3318163) (lf 1071964470836232252) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 15637815433) (lf 7084261376612771282968) (lf 15637815433) (lf 15637815433)) (node (lf 7315497029) (lf 950352988990685192) (lf 7315497029) (lf 7315497029)) (node (lf 140203907735759) (lf 7231916387398939181068) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 1581233) (lf 864777994169171998) (lf 1581233) (lf 1581233)) (node (lf 778263) (lf 1004403882979688484) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 1062930883168141332) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876933) (lf 1080971125838446656) (lf 10268876933) (lf 10268876933)) (node (lf 1581241) (lf 9371873831031705026614) (lf 1581241) (lf 1581241)) (node (lf 1827023) (lf 140752455139384) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 765702100633337892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399822) (lf 900806791724777488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9445602264933327044768) (lf 9150539929242110165056) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040911015) (lf 765686707470549000) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 1153051258388316202) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 2885984269) (lf 900803493190123544) (lf 2885984269) (lf 2885984269)) (node (lf 113813078204559) (lf 950352989259120652) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 140746884087820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 107214597996598) (lf 1171471) (lf 1171471)) (node (lf 12416606373) (lf 8855337962174994251806) (lf 12416606373) (lf 12416606373)) (node (lf 2023575) (lf 1098994318696153126) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466033208) (lf 801734202898137130) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282175639) (lf 1117002669690388552) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124557991190806554) (lf 1116998268757737530) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106994141370981130044981282) (lf 1044957721847988286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956250849) (lf 1044925280483246116) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 123708011454623) (lf 1116992771199516688) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840344261) (lf 8855365006862502707272) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016103) (lf 1062924286098374664) (lf 16712016103) (lf 16712016103)) (node (lf 3178809) (lf 8781505959779352690736) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 109964249595920) (lf 4765048839) (lf 4765048839)) (node (lf 11879669927) (lf 8265042148516679974936) (lf 11879669927) (lf 11879669927)) (node (lf 7583948817) (lf 122605076447246) (lf 7583948817) (lf 7583948817)) (node (lf 9445818464107210014896) (lf 6494019603950962294798) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13892837519) (lf 109955995090979) (lf 13892837519) (lf 13892837519)) (node (lf 31339772796967) (lf 9150666011339979096094) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 140751649718314) (lf 14564368537) (lf 14564368537)) (node (lf 8523833459) (lf 1071953479075741744) (lf 8523833459) (lf 8523833459))) (node (node (lf 88520954912905) (lf 1008922877850550356) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575583) (lf 1008919572671742010) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 140753864646772) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 792724797909237798) (lf 3227913) (lf 3227913))) (node (node (lf 1351813) (lf 1080969471201902608) (lf 1351813) (lf 1351813)) (node (lf 13490512007) (lf 9371873843126332932172) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 6272559594774731063308) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 855785088431390776) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 878288798956634136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819161231) (lf 9371900836136794882072) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 122607358967856) (lf 1990867) (lf 1990867)) (node (lf 1675403390463279188) (lf 1153049057485979662) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12013707411) (lf 136352529055802) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8855301946572114755638) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826971) (lf 140751649767472) (lf 1826971) (lf 1826971)) (node (lf 17181868268) (lf 17181179964) (lf 17181868268) (lf 17181868268))) (node (node (lf 1269907) (lf 1144050657881211000) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 8855337980866691924032) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 792721504474628104) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 8707691958588081111082) (lf 3375385) (lf 3375385))) (node (node (lf 11879637157) (lf 954876376337989648) (lf 11879637157) (lf 11879637157)) (node (lf 972888033719779464) (lf 9150593980134220103758) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177933) (lf 8781388846397831544844) (lf 16175177933) (lf 16175177933)) (node (lf 3490145) (lf 140753058463804) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 1044936279761125512) (lf 8264852997332330070040) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130305886871749) (lf 116007604027400) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 9002803818478277361676) (lf 17114718443) (lf 17114718443))) (node (node (lf 10403045515) (lf 900809546275553310) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1008893184392511518) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 1004407181514620964) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 792723705108496420) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 1144021520621748288) (lf 14295408773) (lf 14295408773)) (node (lf 2039993) (lf 9371900852629469298742) (lf 2039993) (lf 2039993)) (node (lf 1585320401457348696) (lf 127557509644348) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067201) (lf 8781415881189735350308) (lf 17249067201) (lf 17249067201))) (node (node (lf 105014166282391) (lf 1008893184392282128) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 7231916385199915925512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 7231952435987167510576) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 7315218445) (lf 1080947480969297944) (lf 7315218445) (lf 7315218445)) (node (lf 1071978770998050958) (lf 792710506606886924) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194609) (lf 1153049057351761932) (lf 7584194609) (lf 7584194609))) (node (node (lf 43432789794827) (lf 927841584031383587) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443138197) (lf 7822338308443889827870) (lf 16443138197) (lf 16443138197)) (node (lf 5973385289) (lf 950357389318963242) (lf 5973385289) (lf 5973385289)) (node (lf 141303956300021) (lf 1044928582776586282) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12282224791) (lf 927853686511222860) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 954873077803057210) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 140752455188542) (lf 1876163) (lf 1876163)) (node (lf 9482770504547611443392) (lf 140748494700580) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 123708011454617) (lf 112155286781968) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241481) (lf 7231979435594699227144) (lf 15638241481) (lf 15638241481)) (node (lf 3391803) (lf 1153029268558086192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 116559171977232) (lf 13355786375) (lf 13355786375)) (node (lf 12819243175) (lf 7600977376260437671960) (lf 12819243175) (lf 12819243175)) (node (lf 7584096333) (lf 950356288330924052) (lf 7584096333) (lf 7584096333)) (node (lf 1153054011597586608) (lf 792711603769704462) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1140973581) (lf 113254932627491) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 918834384642457654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 1004403883784994864) (lf 16711885001) (lf 16711885001)) (node (lf 2056435) (lf 1071954578587369522) (lf 2056435) (lf 2056435))) (node (node (lf 119309428072601) (lf 1144030864524427348) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325175) (lf 1008922871206674490) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 6493884492663606050824) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 140748628918310) (lf 3195149) (lf 3195149))) (node (node (lf 1324114369164140578) (lf 927851479636181008) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8486430125394151096454) (lf 9371900864724097204300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 765699906978791436) (lf 16040943787) (lf 16040943787)) (node (lf 3293521) (lf 1153029269094957112) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10268778631) (lf 878307490654584856) (lf 10268778631) (lf 10268778631)) (node (lf 855780697633505422) (lf 9150666008041444212760) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632900) (lf 14966587452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007283) (lf 87970862825492) (lf 2007283) (lf 2007283))) (node (node (lf 46730922074131) (lf 900827140743299136) (lf 46730922074131) (lf 46730922074131)) (node (lf 1405189058732695606) (lf 7822320307239519846454) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056395) (lf 1044951123972915250) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 140750240350270) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805797013) (lf 864774695634010128) (lf 10805797013) (lf 10805797013)) (node (lf 141300197744825) (lf 7822338327135587500096) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 1098966279136378888) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 1044928579018129450) (lf 3522841) (lf 3522841))) (node (node (lf 12416589991) (lf 1144027563506122768) (lf 12416589991) (lf 12416589991)) (node (lf 1044953874296242312) (lf 8855446078252865290324) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574827) (lf 6789167508031340363788) (lf 69826572574827) (lf 69826572574827)) (node (lf 3195235) (lf 140753461166140) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 8781695118660283990078) (lf 90119)) (node (lf 11879620745) (lf 1080987063388209168) (lf 11879620745) (lf 11879620745)) (node (lf 13758980235) (lf 9150666047623862812768) (lf 13758980235) (lf 13758980235)) (node (lf 13503584177088541573198) (lf 8707628891700623392780) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 13490004101) (lf 1008913529116033048) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176328683662) (lf 7379517371482252951582) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1098997070630109380) (lf 129757338665068) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443547861) (lf 765693304540315668) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268876947) (lf 954868685058244672) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 7822338321638029361206) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 122607895019576) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985919) (lf 1071986464424575084) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10738679956) (lf 1008889885857349648) (lf 10738679956) (lf 10738679956)) (node (lf 141300197695665) (lf 7822347334334842257472) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 7231862342004387381256) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 8707718980185845383210) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 7527091320773662916632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 112713499443340) (lf 1062965519663857672) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114718415) (lf 1153022669072302092) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 8265006123018195828766) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023635) (lf 950352991003951142) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 140748495519780) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563219) (lf 954873085252239432) (lf 2080563219) (lf 2080563219)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 130856044576828) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358772929) (lf 8707655926492527198244) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140627843104910) (lf 864791188308672528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042054213) (lf 7822338331533634011208) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757368004680) (lf 828737102253850632) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244337) (lf 1044931877553012784) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 100066497314832) (lf 11074183301) (lf 11074183301)) (node (lf 7315365937) (lf 7822284261949826400280) (lf 7315365937) (lf 7315365937)) (node (lf 7583948877) (lf 122604942229516) (lf 7583948877) (lf 7583948877)) (node (lf 141303419363561) (lf 87970460172302) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961593097067773902854) (lf 1008906383028650038) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101167016476820) (lf 8855364983772758523934) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510288921) (lf 950363986388828202) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812360920) (lf 801737501433020464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31337759285257) (lf 954876381639639118) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148511) (lf 927853678659469370) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892515) (lf 1062977069569114216) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1153049058962374692) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 136347495383056) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 9150666034429723279432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 6051171644292049518604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 9003074054247129382960) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 131954482479120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040468623) (lf 9371864807339775852568) (lf 16040468623) (lf 16040468623)) (node (lf 7583899665) (lf 1062965520469164052) (lf 7583899665) (lf 7583899665)) (node (lf 16443662515) (lf 882783596854083598) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 123151745310778) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1116992771199549494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 950367285326413872) (lf 1007709) (lf 1007709)) (node (lf 17249034477) (lf 1098979474886524984) (lf 17249034477) (lf 17249034477))) (node (node (lf 7969822190145161576584) (lf 1144037461594194016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356260921) (lf 1144037459110920250) (lf 35738356260921) (lf 35738356260921)) (node (lf 6778560549) (lf 1152998479547695112) (lf 6778560549) (lf 6778560549)) (node (lf 3326223) (lf 7010555475006696325162) (lf 3326223) (lf 3326223))) (node (node (lf 1892519) (lf 1144024264971190288) (lf 1892519) (lf 1892519)) (node (lf 4899512329) (lf 9372026965513663807564) (lf 4899512329) (lf 4899512329)) (node (lf 7584194637) (lf 6493992581253686394892) (lf 7584194637) (lf 7584194637)) (node (lf 3490135) (lf 140750239547452) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 8781713156148537688168) (lf 1204357)) (node (lf 15637717129) (lf 1144046255204073488) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 950340894362599432) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 6789194529629104635916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 8855256897381701435422) (lf 7583703057) (lf 7583703057)) (node (lf 974937) (lf 1004396186398179364) (lf 974937) (lf 974937)) (node (lf 8523817079) (lf 8707655917696434176020) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876933) (lf 1008911876090257472) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 7822347328837284118582) (lf 12416639129) (lf 12416639129)) (node (lf 1040479) (lf 1062965522885083192) (lf 1040479) (lf 1040479)) (node (lf 9445881521099733975230) (lf 1153012775078117412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 819741997224149008) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 9371873836529263165504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 747672308961034248) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 1153049059365027882) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 3288686605) (lf 8855256894083166552088) (lf 3288686605) (lf 3288686605)) (node (lf 1695823) (lf 950349690724188172) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 1062926485121630220) (lf 7584211053) (lf 7584211053))) (node (node (lf 13758472331) (lf 1116999920575774750) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 7600959365160463040542) (lf 16308953267) (lf 16308953267)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (node (lf 66527500640313) (lf 1062940782262845478) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893331) (lf 1008916280780783688) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 954868679756480570) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 17181597756) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 8707691955289546227748) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329823) (lf 954863182198259728) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 9371864833728054919240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 855758700152324104) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 140749300006960) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 13086703632) (lf 1006706695) (lf 1006706695)) (node (lf 7315169293) (lf 7527172385566955733016) (lf 7315169293) (lf 7315169293)) (node (lf 5302198289) (lf 140751649472524) (lf 5302198289) (lf 5302198289)) (node (lf 132507057856689) (lf 738668408241160206) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671480967) (lf 1144021519950659638) (lf 10671480967) (lf 10671480967)) (node (lf 134152767963284) (lf 8855446048566051340318) (lf 134152767963284) (lf 134152767963284)) (node (lf 15101272277) (lf 1062965521945559082) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302006923448) (lf 882802294725836848) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028832560988168) (lf 1117005970372755534) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575607) (lf 1117004865827602490) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 1071986467847127148) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 765703200144965670) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 927847081589604368) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 8265069198701746569292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960491) (lf 639588116927201292) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 1062947375842558002) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133315338245) (lf 139648916504592) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819193999) (lf 8265096191712208519192) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 116009886548010) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 140747018305550) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 131948912074810) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 7600923349557583544374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 1062972119417978928) (lf 1007643) (lf 1007643)) (node (lf 17181917428) (lf 129753110380604) (lf 17181917428) (lf 17181917428))) (node (node (lf 2080595979) (lf 1144046257687216240) (lf 2080595979) (lf 2080595979)) (node (lf 11806208975238779568176) (lf 7600959383852160712768) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1152999579059339272) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 9002803834970951778346) (lf 3293461) (lf 3293461))) (node (node (lf 12282290311) (lf 1080976068271767568) (lf 12282290311) (lf 12282290311)) (node (lf 119310502109321) (lf 9150539936938691559502) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 7231862344203410636812) (lf 15906726093) (lf 15906726093)) (node (lf 3375457) (lf 140750642249788) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 7379409281792660979736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167947789) (lf 950356287525617672) (lf 5167947789) (lf 5167947789)) (node (lf 17114734831) (lf 8560081960708442816524) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403029131) (lf 878301993499017246) (lf 10403029131) (lf 10403029131)) (node (lf 1974449) (lf 900806791725006878) (lf 1974449) (lf 1974449)) (node (lf 974871) (lf 116009483075620) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 140747420958740) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220741) (lf 1116998271643877440) (lf 1220741) (lf 1220741)) (node (lf 12953526425) (lf 8265096208204882935862) (lf 12953526425) (lf 12953526425)) (node (lf 2089183) (lf 116011227922492) (lf 2089183) (lf 2089183)) (node (lf 17249067257) (lf 7010528450110397169700) (lf 17249067257) (lf 17249067257))) (node (node (lf 10551960982613777367054) (lf 918821190502694928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027619828400288) (lf 9371900858127027437632) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266164902) (lf 8707628889501600137224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 801737494722134064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 7315218469) (lf 918817891968040984) (lf 7315218469) (lf 7315218469)) (node (lf 131405532717199) (lf 1004396184787566604) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210993) (lf 8707718963693170966540) (lf 7584210993) (lf 7584210993))) (node (node (lf 17043571204107) (lf 878307492667850806) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443187379) (lf 9150485867354883948574) (lf 16443187379) (lf 16443187379)) (node (lf 9076798002143725928598) (lf 140751649685542) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643491687329514818043960) (lf 828755800662409258) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546515) (lf 1117002671837872200) (lf 10671546515) (lf 10671546515)) (node (lf 4362575931) (lf 1144019866924613690) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1062965523287736382) (lf 1892581) (lf 1892581)) (node (lf 141303956250817) (lf 1062939679261163556) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 12953329817) (lf 1144014369366392848) (lf 12953329817) (lf 12953329817)) (node (lf 112713432342661) (lf 9150512912042392404040) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257865) (lf 1071931485487333384) (lf 15638257865) (lf 15638257865)) (node (lf 3211577) (lf 1153025970023153712) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 112161125400592) (lf 9597689991) (lf 9597689991)) (node (lf 12819243179) (lf 8855337958876459368472) (lf 12819243179) (lf 12819243179)) (node (lf 6510190665) (lf 1004407180038225934) (lf 6510190665) (lf 6510190665)) (node (lf 1085498367919587504) (lf 765690006005432334) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927828394254614662) (lf 109962102112314) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930791) (lf 9372026940224896368670) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 140752455024682) (lf 15101272265) (lf 15101272265)) (node (lf 8523833451) (lf 1098975076840013872) (lf 8523833451) (lf 8523833451))) (node (node (lf 101715631349909) (lf 1080980471888609364) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114341567) (lf 1080977167783411770) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 140753864745076) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 855775192826740774) (lf 3293449) (lf 3293449))) (node (node (lf 1876133) (lf 1116998268757737488) (lf 1876133) (lf 1876133)) (node (lf 15503843527) (lf 8265096220299510841420) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 6493920523659648335884) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 882806686598266936) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143286557491204) (lf 819744752580083736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040583335) (lf 8855446045267516456984) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 116010826072120) (lf 1728659) (lf 1728659)) (node (lf 1675405039932047444) (lf 1153055654555844622) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 12013756563) (lf 139648916504634) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 9150449851752004452406) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 140752455073840) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1044939577892864062) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 711652306021711888) (lf 1269899) (lf 1269899)) (node (lf 1441187619047669808) (lf 9150485886046581620800) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 87970057519112) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 1153022671085568042) (lf 3408153) (lf 3408153))) (node (node (lf 12416508069) (lf 1008919572671741968) (lf 12416508069) (lf 12416508069)) (node (lf 1044945627757707400) (lf 9150666037728258162766) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 1153011673955860492) (lf 15906676941) (lf 15906676941)) (node (lf 3514795) (lf 1071986461069115452) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1044936280432230536) (lf 8855148807692109463576) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 112713566560397) (lf 122604673794056) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943823) (lf 1153018271025725452) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 1080950779504181278) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777863) (lf 1062965521542905892) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 828752502127525924) (lf 17114783987) (lf 17114783987))) (node (node (lf 1237015) (lf 918844288233209928) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 8855446061760190873654) (lf 16711622809) (lf 16711622809)) (node (lf 141302345441441) (lf 129749620514876) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358969585) (lf 1153014974101405732) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 105014166282383) (lf 1080950779503951888) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 9150666030031676768320) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 8560081958509419560968) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326247) (lf 8707691961886615994416) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 89620398407696) (lf 13221568645) (lf 13221568645)) (node (lf 4094042149) (lf 1116976278525132824) (lf 4094042149) (lf 4094042149)) (node (lf 1071978770998018190) (lf 1004399483322499084) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584161841) (lf 1153051256375050252) (lf 7584161841) (lf 7584161841))) (node (node (lf 9961376916589078724614) (lf 927841584031490102) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12416491669) (lf 8265060166213724373022) (lf 12416491669) (lf 12416491669)) (node (lf 8120901717) (lf 950360687853895722) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554745) (lf 1062942981286101034) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 954875282128011340) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 1008916274136809530) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 1044951125180874820) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 8707718976887310499876) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079192) (lf 113254932627472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803273) (lf 8560145008904202862600) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 8707908134668730171440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 116561319460880) (lf 10134610055) (lf 10134610055)) (node (lf 11879637135) (lf 7822338305145354944536) (lf 11879637135) (lf 11879637135)) (node (lf 6510190609) (lf 116008409333780) (lf 6510190609) (lf 6510190609)) (node (lf 7852679219) (lf 8707655914397899292686) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 113260637044794) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841255) (lf 927841584031416374) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 116010288382000) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 101165807665208) (lf 2056427) (lf 2056427))) (node (node (lf 6789122479188201341064) (lf 1144030866671910996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833759) (lf 1080980466318344250) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 6789032397843495747592) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 1153025969352065062) (lf 3244301) (lf 3244301))) (node (node (lf 1324114368157466630) (lf 954873077803057168) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1646665) (lf 8855446073854818779212) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 792721504743063564) (lf 16846250155) (lf 16846250155)) (node (lf 3375445) (lf 1153049060304551992) (lf 3375445) (lf 3375445)))) (node (node (node (lf 110511187370119) (lf 900809545872900120) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731369638) (lf 9372026936926361485336) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762089264516544363790356) (lf 122608298491966) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114405) (lf 1062937482922655764) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243006692703223812) (lf 918839888039215168) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405189058262908952) (lf 8265042165009354391606) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1663131) (lf 1062965522482430002) (lf 1663131) (lf 1663131)) (node (lf 14093884494345342271550) (lf 140750643003460) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10805797005) (lf 900803493189845008) (lf 10805797005) (lf 10805797005)) (node (lf 106115691323553) (lf 8265060184905422045248) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 140748226887688) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1062942977796046890) (lf 3359007) (lf 3359007))) (node (node (lf 11879637129) (lf 1008922871206674448) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 765688906493804556) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309923) (lf 140753863868476) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 1153049060707205182) (lf 77978150488493595035746308)) (node (lf 15637815461) (lf 1117015860944044048) (lf 15637815461) (lf 15637815461)) (node (lf 15772278987) (lf 9372026976508780085344) (lf 15772278987) (lf 15772278987)) (node (lf 13503584177088541540430) (lf 8781415867995595816972) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 13490135177) (lf 1080947480969109528) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 7527091324072197799966) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 130856044986478) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007269) (lf 8707628896098669903892) (lf 2007269) (lf 2007269))) (node (node (lf 10268876947) (lf 954870336271843392) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 8265060179407863906358) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1004407182856798264) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 140753461575790) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10738679948) (lf 1080947480969019408) (lf 10738679948) (lf 10738679948)) (node (lf 141300197695649) (lf 8265069192104676802624) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 1153025969620500522) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 128654337392778) (lf 7600878297068635340824) (lf 128654337392778) (lf 128654337392778)) (node (lf 129756131049612) (lf 1098994316682887176) (lf 129756131049612) (lf 129756131049612)) (node (lf 9372026984762366017742) (lf 855760899175579660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140957195) (lf 1080953531370700830) (lf 1140957195) (lf 1140957195)) (node (lf 11289920813158002606098) (lf 8855301933377975222302) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728663) (lf 950356289538883622) (lf 1728663) (lf 1728663)) (node (lf 9372063017957968363702) (lf 765703206855852070) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080563207) (lf 1008916274136809507) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399027) (lf 900825483422728250) (lf 34638710399027) (lf 34638710399027)) (node (lf 843877) (lf 130856849883196) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 1153018272636338212) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627843072142) (lf 900819985864507408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412128261) (lf 8265060189303468556360) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860044872) (lf 7231952413996934955016) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309873) (lf 1062946276330930224) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 107214597963792) (lf 13221666949) (lf 13221666949)) (node (lf 7315267597) (lf 8265006119719660945432) (lf 7315267597) (lf 7315267597)) (node (lf 5302231057) (lf 950363984375562252) (lf 5302231057) (lf 5302231057)) (node (lf 132507192074417) (lf 1044923084010487822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671480971) (lf 1008913531129298998) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077988) (lf 8265096195010743402526) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120901705) (lf 1004407181917274154) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360888) (lf 828759099197292592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573011789929414664) (lf 954876383787122766) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 954875276826345530) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990891) (lf 1099005866588143720) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8781713118765142343716) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 139646432919568) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 9372026963314640552008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 6272532573176966791180) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1153051258790969392) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 136350381572112) (lf 1122313) (lf 1122313)) (node (lf 12819194023) (lf 8265069170114444247064) (lf 12819194023) (lf 12819194023)) (node (lf 7584096273) (lf 140751649538068) (lf 7584096273) (lf 7584096273)) (node (lf 16577880243) (lf 1044913185855340558) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288473613) (lf 123158389325882) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 1144014369366425654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1044951123838697520) (lf 761883) (lf 761883)) (node (lf 16846332141) (lf 104464342564924) (lf 16846332141) (lf 16846332141))) (node (node (lf 7969822190145161560200) (lf 1144037463741677664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356260913) (lf 1117024657037197370) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709733) (lf 720654014831771656) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 7231916403891613597738) (lf 3178773) (lf 3178773))) (node (node (lf 12282290311) (lf 927853678659469328) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 9372062994310682837068) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144652) (lf 6789140486433576091660) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391835) (lf 1044942872669356092) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1153052362060709992) (lf 1335429)) (node (lf 12416589961) (lf 1144050653250650128) (lf 12416589961) (lf 12416589961)) (node (lf 5167996997) (lf 116009215262728) (lf 5167996997) (lf 5167996997)) (node (lf 132507192058063) (lf 792710504258076684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2885787659) (lf 1116999920173121560) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446929) (lf 9150404802561591132190) (lf 62126769446929) (lf 62126769446929)) (node (lf 729111) (lf 950356289404665892) (lf 729111) (lf 729111)) (node (lf 8121147447) (lf 1153018271562596372) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253525) (lf 1008913531800387648) (lf 1253525) (lf 1253525)) (node (lf 16711622839) (lf 8265069186607118663734) (lf 16711622839) (lf 16711622839)) (node (lf 778271) (lf 1098994319904112696) (lf 778271) (lf 778271)) (node (lf 9445881521099197104318) (lf 6494019616045590200356) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960965571011592206) (lf 86865311154192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231119008) (lf 8265096213702441074752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577847527) (lf 6494019600652427411464) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 8781713122063677227050) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 7315267627) (lf 9150404799263056248856) (lf 7315267627) (lf 7315267627)) (node (lf 5302181903) (lf 1004392886252634124) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946225) (lf 1071933684510588940) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13758472325) (lf 1144021518340046878) (lf 13758472325) (lf 13758472325)) (node (lf 16308920467) (lf 7822320294045380313118) (lf 16308920467) (lf 16308920467)) (node (lf 2023623) (lf 1044951123167608870) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164312) (lf 140748629737510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671562903) (lf 1080973872671359048) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 1008911876090232890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 17180647484) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 855774093315112996) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813471) (lf 1008906378532012048) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943859833552900) (lf 7822347338732888768584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145191) (lf 882780298319200264) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 8560145030894435418160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 105564055535632) (lf 2617319431) (lf 2617319431)) (node (lf 7315365901) (lf 7600959361861928157208) (lf 7315365901) (lf 7315365901)) (node (lf 7584096335) (lf 950352989393338382) (lf 7584096335) (lf 7584096335)) (node (lf 141303419347121) (lf 8707601871202370748430) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124955783) (lf 105564055535674) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 9150593953745941037086) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1071972721200316458) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 1044931881311469616) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88520954929301) (lf 1144027563506122787) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691372703) (lf 1144026463994478650) (lf 106115691372703) (lf 106115691372703)) (node (lf 1597603) (lf 140753327775852) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 1153014974235623462) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 954868679756480528) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 8855365009061525962828) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 140749434224690) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 139646432993296) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040583339) (lf 8855392002071987912728) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 122606956314666) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 1153025967741452302) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 131954482479162) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 7822284278442500816950) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1071972721602969648) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17181917420) (lf 130852622024764) (lf 17181917420) (lf 17181917420))) (node (node (lf 3959676955) (lf 1144046259834699888) (lf 3959676955) (lf 3959676955)) (node (lf 11806208975238779568176) (lf 7822320312737077985344) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 666607515668217864) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 1153018273038991402) (lf 3326229) (lf 3326229))) (node (node (lf 15503646887) (lf 1117004865827602448) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 9371900865823608832078) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 8560027917512914272268) (lf 16175177957) (lf 16175177957)) (node (lf 3408225) (lf 1062977062656868412) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 1044936280432230564) (lf 7526983234382605828120) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7315496973) (lf 1004399483054063624) (lf 7315496973) (lf 7315496973)) (node (lf 16175194319) (lf 8707655913298387664908) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 107212987383838) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 918821190502924318) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038938879508502) (lf 122606552842276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114800375) (lf 1153025968144105492) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 8855392018564662329398) (lf 16711688377) (lf 16711688377)) (node (lf 1826975) (lf 122608297689148) (lf 1826975) (lf 1826975)) (node (lf 17249067249) (lf 8560054952304818077732) (lf 17249067249) (lf 17249067249))) (node (node (lf 86441664369572064459407374) (lf 927828389891653648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1153014972222357512) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 1153019372953288752) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 4093992973) (lf 954846689523875864) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998051014) (lf 792710505801580556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 8707745985290935238668) (lf 7584194665) (lf 7584194665))) (node (node (lf 17043571204103) (lf 900819991971561526) (lf 17043571204103) (lf 17043571204103)) (node (lf 12013838485) (lf 9371846796239801221150) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 950356289807319082) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 93469226270762) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282159251) (lf 1144024267454660680) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 918844280247222330) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1062972120357503038) (lf 1925349) (lf 1925349)) (node (lf 141303956119745) (lf 1071946878650122276) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15100813465) (lf 105557411708944) (lf 15100813465) (lf 15100813465)) (node (lf 125908377215173) (lf 9371873840927309676616) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 1098953083654209544) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 8560172052492199690288) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 112163272884240) (lf 10134560903) (lf 10134560903)) (node (lf 11879669903) (lf 9150485864056349065240) (lf 11879669903) (lf 11879669903)) (node (lf 7583932489) (lf 950350790772703252) (lf 7583932489) (lf 7583932489)) (node (lf 1153054011731837104) (lf 8707628892800135020558) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9346855575561) (lf 109955995164730) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 864791188308705334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 950357389721616432) (lf 16711950553) (lf 16711950553)) (node (lf 8523833403) (lf 140749300826160) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715631349897) (lf 1117009266760155220) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117023) (lf 1117005965339246650) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 5239505895649074839560) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 1062940778772791334) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 1144019866924613648) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 8855392030659290234956) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 666609714691473420) (lf 16846282987) (lf 16846282987)) (node (lf 3211591) (lf 1062950674377441336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143287027277830) (lf 878301993096364056) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16040386703) (lf 9150593950447406153752) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 122607895838776) (lf 1744981) (lf 1744981)) (node (lf 16712114419) (lf 765699907515662356) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 139651063988282) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 9371810780636921724982) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 950360688390766642) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 1062953976402378814) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579283) (lf 819738698689216528) (lf 10671579283) (lf 10671579283)) (node (lf 1441187618913452080) (lf 9371846814931498893376) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547813) (lf 882793497022201864) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 855777391849996330) (lf 3424537) (lf 3424537))) (node (node (lf 11208532105) (lf 1080977167783411728) (lf 11208532105) (lf 11208532105)) (node (lf 8560262138234951729288) (lf 9372026966613175435342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080994218402152652) (lf 747674507984289804) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3539297) (lf 1099008059235991612) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 1044936280432214152) (lf 9371657641756916432920) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 130305886871693) (lf 1004407179635572744) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452495) (lf 1153019370537369612) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624270987) (lf 927848736225869854) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 1144001175226892318) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023641) (lf 1062972118612672548) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 90170691387428) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579607) (lf 927851485340483656) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 9150593966940080570422) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 129756532932668) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358969537) (lf 792723698397610020) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 105014031999119) (lf 1116979577059786768) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 9372026958916594040896) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 8707655911099364409352) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 1153022671488221232) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000375941) (lf 107212584452112) (lf 10000375941) (lf 10000375941)) (node (lf 3288637453) (lf 1143997876692008984) (lf 3288637453) (lf 3288637453)) (node (lf 8781650092016033906830) (lf 950357387305697292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 1153055654421626892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593089371192508422) (lf 927848737836482614) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16443187365) (lf 8855355976573503766558) (lf 16443187365) (lf 16443187365)) (node (lf 5973385241) (lf 1004403883382341674) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283625) (lf 1071950180540858410) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6715326495144419672198) (lf 954875284275494988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 1080973869248479290) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 1062965523690389572) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 1153025969217847332) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 116553870163984) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 8855446071655795523656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081641) (lf 1153025967338799112) (lf 16712081641) (lf 16712081641)) (node (lf 3350935) (lf 8781695110963702595632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 123156241842192) (lf 11208351879) (lf 11208351879)) (node (lf 16040468647) (lf 8265060162915189489688) (lf 16040468647) (lf 16040468647)) (node (lf 7583932433) (lf 1004407180440879124) (lf 7583932433) (lf 7583932433)) (node (lf 7986896947) (lf 1153018271159943182) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973577) (lf 113262784528442) (lf 1140973577) (lf 1140973577)) (node (lf 105015642841239) (lf 954863182198292534) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 122607358148656) (lf 16711884953) (lf 16711884953)) (node (lf 17114816755) (lf 855785095008075832) (lf 17114816755) (lf 17114816755))) (node (node (lf 7969714099905612644488) (lf 1080987066810892384) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114325151) (lf 1144030862041055290) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 630578718649188360) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 1153049059096592422) (lf 3162383) (lf 3162383))) (node (node (lf 10847144912192639614982) (lf 1008916274136809488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028807) (lf 9150593979034708475980) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 87970325954572) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 1153055657374416952) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13490004103) (lf 900827138058944536) (lf 13490004103) (lf 13490004103)) (node (lf 1071953479747289230) (lf 9372062965723380514840) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726248130400632852) (lf 116011631378500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114389) (lf 6272631656766815633428) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182981044251920580612) (lf 918841539252813888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 8855337975369133785142) (lf 12953526455) (lf 12953526455)) (node (lf 2056347) (lf 1098994319501459506) (lf 2056347) (lf 2056347)) (node (lf 115457101795695841518534718) (lf 1062977066146562152) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403094669) (lf 918817891967762448) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744817) (lf 8855355995265201438784) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 6272631650169745866760) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 1071950177185005610) (lf 3408159) (lf 3408159))) (node (node (lf 15637815463) (lf 1080980466318344208) (lf 15637815463) (lf 15637815463)) (node (lf 5302231115) (lf 9371954912317672259668) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574799) (lf 7010528436916257636364) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342691) (lf 8560172060188781084734) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p35130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bc0c4518185fe0e3a172c1490ef21aca171c2e309660b92815d02b0321457635185150e3645728bfc689091145f626c914382660c0c8a1517b8d1a0cf48765179832245de8688374a2eb1434346833d0dae0a3c37c9173a19e0dca8b8c5a9104145be23790768f7720bc3dd516d88da0e8c23d516b806e02c23d6c8330f59443e0b88517025e136480a90570a460dec0c3910f030945a630d9162a2cf0b040c25165a1fe207a3f0c8330fc2125a8b1c69d0d4215428b0c56f0bed457e27690f08f9311bc08884d30911147e28884d50a3d1df63be866d1066207c35947c78f921f1a87cc77321f205228aec6d90e19456e037814ca2b31a243765157862a05728aac3150729454e284868f0dae0d1c37c91010a3545463988522a29f1c64291514d898e167c35b51498a2206bc8a4510b82e2442a8a5d0110045452609d83592029451e1a6838ea23716ac88d91458db61bb28a1c10f02c1450634d86c8a23716dc2a885e90dba1baa3f9c7c10f8a20cc3fa877d0fe6446c0c850efa1de047c3fb81910f0b1f243c247af904a1eba89fc7f1227b20943bb513b8d321a542a8410b8216008a869d0d3032144e63e087c510661fd43be87f30322139c28d50eb868243ac87d50cfa19e20c289bc613086d44d628a8357034613fc386510da21a1df2899c4730dbe19aa898c783220a0dca897c46f091144b61d884849dbf04a43ef4ecb9dbe0dac765512b88de1212894c7f50fe5449e0888488a24b0c1436451238b9e18fc85f5121a05e052288fc11f0fbd447628a835f0e19446e247851aa233186c3108550a22f185438551158e3a1a5c28a86770cfa1b6488a47758a0611b408f84c50a1e1dd288ac70b222718243068550a223137c0b0510f82ca024c02a90e8a1bf143486f510d90661fb2885c517069e04ec0d150df8a361fb4419877d1062437a884c4df21b5441e80b83710fe644163fa87c4a1ab14440db90d4a207136c2de86cc8e6f144426b8736a2031fb487fc833106143f62f986eea1f7143434983410df143e607c8184a1ef1fb480b50f5821e0612879c111030943c6286869306961be239bc1b90e6d43be262851aa1db1be4875c83110661f041b850e9821a041401150e78a224352872c5110a45438e1e783f88fbf143c19d816f03211dd623f87df105e1dfc3ba818f01be051a39bc7370a45438623684b908fe411c80b50df8322125437c50d589ae435286ec5870e15436e0998160a1b319dc33e8550a1af1fd43c150d58e52148a869c37121a31df4867c8330f81433609986a305cd432e19f82f31dbd41c62889070a193133c24350c78762121a862c2f7099605323c9c0730f2620ac3a750c38d461c323bcc8270fea1de285fc5670bed07460e590be837f06fc0e850c1807e008a85fc097044d076e16a858303b542f60508500a177017425a5059893a127c82c50b98ed620443c650b78d3642d626d85c30d95076e0df81da8fa71fac3e950b38f2e1e1a858c41f0a0142be1e883f8a15b107428050ab8b021692854c3d30045429e1cb847907591b3e26784b48d8f1b1c24f86ce900b1e9440e88048eb720b43ad473d8e7a001a852c1c105a60a9239fc73f000d421604b9084a1470e7c28050a18c66168284fc5dd0a01427640b882d1005423e8478290878f0e6c21083c6a1370e5c2b08479075d426620d85008f5320ac3d4477b829a1d363a6877a903713ec21347478ce604043a3881aa12f018425a509587360f1a849c397075e206633987ff8fa2204440c479790561e4a3a0c7410f2d1d2e299874b0ffd42462e885d30a01423e3c9882b0f4507c62a8802303e2154401186a5211b04f4175479f905a1e7a151c0ed0545422e1cd80490af20f0a844c7090e75421e1cd80490af20f12842c5d5044d1db60e081da8e8f1d1c3b650838baa17da840c7950f5720b43d5507f89420baa83ec405084d41ee26e83f8a0f3412c0c45077899e122283ac75d0f9f20743e7478b903a1e2a839c5df0146089a838c4cd0a4141be0e1805103b941b6419877ca0d741bc836906b08ae11044fb506fa0de41ac4f0844513b541be8378ba9088e2eca837c45f08a62e8a836c46508b211345e7506b93ce27b422589d8a0d3013c2c081dca0cf126c24c817501461402832c1b920c70c4c1ca50618aa2183c2fb505f8d1a1adc82ec37520b7208c41287c2a0b3144428e870b09f610da81dc5112075415e0b881a0a0ab144c81b4f09838206fc0e18f08988f311c62484b4a0a741443135027a04e06a41fdc17900450fd61fd849d07e941462ec85d70a01413e20385010bae10fa826c4dd02c5412e0b981750045412626e8164a08f1fbc2d4c82f0fbd169e2d485270b4d4116204843ea087071c0e4821aa083145425a87010a0140fe1af8b428927125424986f8a07b144c1e7903b880210e281cc511206f0f3c21e5035879e144421c50338a22147a818c401084540be3be88330ee540b6287816f0dae064c815c6f902cf1e0c3fa883882bb059c250815ca05315f42e68602a04f04d40bb81a88ad315a42e250258bda17d42a85023810e0fda810c4cb05ea1aca80fc33f20254076318862d1fdd406e259849f010e043c80cc31902c5405e28484b90a06146a80ac1710345404e0948190a023025404c85009bdb37b401680291ac137b66f680251b09) (ReplayFast.packedGroup 6 0x42c40c3525b80860f0a92cc82b043d495e0679056a4ab024c058525382e204ec1ac81a2a4a307a43528594a49f00f4044524d83a602c288ec6d9223946de0b791b6a49701540445249a3921402923c4950d654916180910ea487165c1fb5241807a00dc215523f8be643f48ec923d89f6109c2118043078948ee2018550a4730d6488752378d3e0ab4335523589da1be2919d0110161457e83690ff2027457c8095231899a45fa917c7190db248b6351835b0e1948ae2669032a4531a3437b5227a4161de48da5225807202228fcc037084904de09b91f8a44702b49065221a4161de4810521f806e02c40098088a43b1b5c90dc68d0df148668288435081546d617a91b4a42f19b43755215879e10e2909c4cf22fd12162429211a3921bb2907c0ad004548362028424a417048c17a814ca41315e41664823827a208a903c4d70e6640ca902c4d70e5240ca901c7ed0a35480630b843aa08f405c823847aa3ff440428d44ef89de20e28fec135004547ee1af9192a3f30aac07b51f78aea0f0a8b8d17108f547d62008436a36f1b5c1a2902aa2a704d407b51398916422c166511b8db21c3a3f1c7450fc5413e38c904ea21f0784175508d83ce4232870c1e1043902ee05d90938e7a1d9a830c5db044d413e351902d8db21c32813c6d90e1520ce02383c2905f0784171482d83aa074c84a40fb804e03ec039873f0ea120ae01c803d090d209602d84b4904704dc011481d8b9e418240bc7272235204e28491388fe714243f948118ac2424a406c517204d202e0b791b69013140c87047fd8986454a3fdc1b5221d1fd6289904e85470d2481641c5838a0a8a0c9c50f032507660e081d8854f071415342a5838a0a92154c1c5055107760e081dc844b070c11243ab872e0eaa1d6c39707590ea61cb83a8875f0e5c1d7447f88da11fa23dc46d08f51be628686f8832f143c0cb418f8a1e063a0cac50f03291bee28686fa8def143437b46ff8a1a1bfa277c7f509dd1d263fa87488ea720743a947d7905a1f5a39fc82d0e7d1fe641688168f9b20b43e64769905a1da23c4c82d0f111fae416880a892f209424b47e9904a208a3b8c82f0ee11ee641987b88f7f1efc40947e78f7e20223eac7bf0fa91f6e3f587da8ec71fac3b147558fd61d52095c81102551ede40887b68ed720443b54533905614ca39ec82b0e791f96415880c8ebf20ac3af45338ff214ca3f1c7fd0a651f5e3fd853289df1fa427747718fce13ba24bc7e3092d1d263f28496879b1f5c1e6412b8ee204aa003c749000d1d0e3a18006a3e71a348c5c6d702de462a8f8c58103bf07040ef51ef825206462878190a25b133c89651ed82e206ac09781a28dfb143437e50218d1e408280fc50f203d437628a90dca377137c8dd51978db2465a8bec1b722f944261889108a19311bc864514f8a2a453a8a8c51122a1426e019909aa16f0c3c85b50578a2e415a822c51320890efe1cd83be878b0e6c1e2466b88e619aa07bc47501ed14962888524891711bc245448788de121a205c39f08150f061cd83c087870e6c1e144398a2610e21edc39d07b5089e0e582268877144c21d44378a2610da21ec513087910fe289843e8e271454389470b8a2a1c2a387c5150e1d0ac60e682b0834f145c0d350158a2e40520d0c5170341068e28b81a2834b145c0d2470d8a2a1c32388c5150e2147ae26a8520a21706b488551938db2464a8aec35122b944ce34e9132a10b072c8425073839641ca8f4c3b50849479e09d83590353145c0d4511b8d02446c36351e58cfe1b22244c4d108de0464244477b898a405c3bd87f6a3c71c9c34084850dda47648e4468582460b6a1dbc46f0d0a0eda86ec6a121b9478636c90c2a3bf47648ed86eea3bb19ec889517f88de04648bf51db8bd2458a8ecc5ef0d0e1bca8ebc513079e12d28eac47919e1148628885208a37142428d51d38a1e047c0c851d1a0b60dba8e7c6810d9147368678374a3971f041b951c98dba1b6c2a851c789fe1bc2882c5ef238d1dde3bb88250f860dc23c1c783220a0db28e3c5e90aa1471630b9036a2f714348bd51178e2e1b6488b51c38db20d7c8cb517b8dae45ea291c5110e5a148a8e0c6b7103e20c6419850d10621be288bc515222d46fe39386d90a2a1a5c88b51258d361a0489251bd8dae14341a386930df1437e86f848f091a40aa8ddc69b06221b328dcc681063a1b1a8dbc4c30dae0d2486f51b58d1e1ada8d9c5970d6946ae26991aaa187145c1ae90c2a06f145c069903688fb11b423e51b18a2e13640d88522a34346841bb51798a1e45e28cec4d1233946be0e382c6a35b1c5434b86c88e8b001c3f58744a1df143c87751ab8d12449a8d4c11f0291404e287834b202544de1e79136a34f1a0437651a58cda1ad28d1c72d0a3d465e28a9196a34305248cfd13d0f8546762378488a25b11bc89650c788de431a8cdc7f723331f1c1bb51978e2e18543875195894212cc36446c58be61baa242c6990b561b121dbc3b70909464e28a87150d2e1c3283bc46f0d1241da244c67f091146463e08374a24f11bc893518f8e4e43f2869c50f21a5433618190cca31b0cec08f837121a21f7a81cc6252071462e1a4902b8a1a40aa172c4cb05c946268b886b2a1db1434876411b8cda1bb2085c11b0215461e3978297071946162008500a307)) (q (ReplayFast.packedGroup 6 0x4fd602c8022a7e701440ec53f18b0e144c28a85cf0c7e189a9f7c58303b94fb604980d4a7d70c0496853e980a216040ee53e785fe0baa9f2c4f303114f8e1618188a7c3024c9eb53df82c606f23d2c7530f494f760ee93db8b464f663f3879ca7af015406a53d589b243929e9c4df0d9941d601783ab20ea02aa031c06300be10e29e8c72f27714f3e03993cd8faa1d5a9e5c1b503154f2639591cea78f134433f912a8c1f183c1ea8436a78b10042f893c38776108a9e0c3ef0ad600f41e253bf9c1e3c7c1268fa6a77b16e436550a58cba42929ddc03d0ad60fbc1e153b98baa4ede2b985f6a76b3c1476986391e014ece0888486a763190c2fb53af8db21c6c8ac53ad8ae215d437953aba7563eb479382491c394eae9d58f3b047e38ca9d5c23d048637d2791cf231ef63ccc1148fa49e473c8c115823d1e2d3c8e79182311ed14ea62fa86eea74f4e9c78e8e0b04923e0a9d3d38f046e08c46fa538fa71e3cea9d2c2cd274703cc158538da7464e346fe82351bd14e3611d938ca74738b479a82331ef94e869d0823704923c629d0ce05046237c29cfc71b25814e7645888b322c54b0618992c0a7373fcc7a2cf8d04623d129ccc71b272f1b64377539583aa1a1c163539392c6167c4964f219eca3c841188fa0a7232584496844b12954e3e71982331f0506ee0dd91509bb3376c1188dd8a71b0934789538b81024e2603d8022a70f13348725385a70a11742338a60a70b261c22d897ea70706b49b253818986146a9bfc4a106a640529bec26904314c7e0228049090d4bbe094868f09860d2c98f9093a5de146a080c02723a60654275816d02d6013424b81010732424a9bdc5f30cb5431e267912d218e19b407c931ca6f30f4c1f953778996052298ec68f26394dd62e083f8a6e716bc9b8c1e50b294dbe26790c6a6db133c1fc536b8b2e1ada9b4c53f0b894d9e01f8043090d4d960b88186a6c7184413f509f844e41cc84f43fba6aa069c0d2813907f545a68b187108e1b1c348b4870ea6c3131428d535f837e168c3f38790a6bb3b1476483291d614d6e27d8422a3df128425883f6a21b44348f753598e5e43f29abc1ad26a5454e0bb9152a6ab04d480a535382e206129a8c5a300e64d3e3aa8806a69b13ec38751fd827247f289ac4bd098e2942392c72521ca127c2509134a5734ae435b534b81a606929a4c06707e54d1e2a385f6a24304a489091eea68b089c13886e10e254cfe99f9347268a3d8c1248df8a68f08a411f823d1bf94d1611882331c1d4cfe99f8f1f1bca08dc787533fa67e378c1218f12a68708a4120823d1ef94d0611882351f4d4cfe116822b1bd14cf6077813ea6773eac70d82371ed94c2e9858148a667130c9995339823e44848e95337808e425299ac4e50a354cce25e84cb14d94cc6283847e8b17162c2c484b4a65b4cb421c532f94e213145fe532d84f210da995c231047a3dba994c5f301614c9e346868f13694c960918148a6470e8c23e53218d1a1a3c590531f89ce1394815531d82460b9298dc4d521c94c6681090c9a2ca46f2824c087061a04cc82443b985c60adc10a41178772045c8645317887a4c5624e9032a47b468c2f9923d21f94c4e2f99030a61f1bb437984fb0db617cc98752c986161a6c96453118be6108a987c81d086d4c36069903ca61744f43f89016a613136c2de83f0a60f0c1c96053058dda1bbc2f6856f22c54c0e0058088a2830c2c8a0467d8e62135c33e50e185264382980c09d00454bfe20080d3087d4bf614982d8a5f7185c32c52f98d464baa97bc2ff25eb0d348c352f38cda1fa481052f1a02e4bbe8af87eca3bb47743855113a3b6444c38552ed80ce0fd2975c6150e214ba61d08424a5cf0c2c14b92bea5931cd4881510da21a405a33ec6d90d2e464c3858379235a1b34377867d0cee161c96452e58b664722971c35523254b861aa86250e214b7e8369278a5bb12cc0d452db85920b3415581d3258a008a96cd017068a05bc3f6906d23dd4b5e3d887af21ae404e41b9012a5ab05bc1a486d721bd4b4e34686b2a5a3078410b52cf80fe021401152cd83aa085a2ddc5b50b761542965c71b0db21bb2964c5cf0aa14b1e00592c5815a41e2961c0b9031d0b663f8913d0fda1eb40918149029a03e403382c9043a0a6c0eb82d8a5830a4c1c6525f82de497a95fc34d07194af67dd84791d1d187e2df86c68c33187c30c8550a57715c41e1417982f203240d051b7825246da95cc749104d4ade3498497106d4ad61eb80d120754ace3c28828a56312b407b52af904e4ab6894851aa5570c640ae52a98fd21aca953d25b03114a9625783f8a547078410d52a1879e10da94fc07b0262057a8edc5ef23b54a762598160a53713f4213529980864a5e2ba83c4a52b02e40c9529389be16fc19286cca5230f142b88426a51f06a4063c0c7019a008a946d1c703094a2e059928988024802943d04b03094a1638e86970d994a0e0f18064a5031c5436c927f8d2e1c2a93ec5b90aa1483e057920ea4f7137c1928162a0fb17cc056907ca4e3043c9385279868a05bc8f75277894a140293ac6210c364362939c5cf0bed49c618e815ca4df016410b51e18e324782936c4af087d49ae36c8717245949a61ae81a2a4cf17cc932c42324c713ec378526181720a8a8c4d18908fd497e1a491d2a4bb) (ReplayFast.packedGroup 6 0xe6c1ce93089a67137c8924d1389be11c41ce869b1a0f04cc25a4d058d02137c18e91ac99db23fc1d1890699c70bdc9bb4409881210e266dc71d24fd120e24183c48b6716cc93e45d78b0e175c2a84cc78b2e4faa65fc4e509da43ba651c4cb219246d264fc1e127cd32461e28422983f307c6178c97210a32366488c9f198608f46464c9f84565002648ccdf192208c465c4c9b8012004c0584c97a8ae325c11e824b19d9325e6488245193d0f1e0218571078d0b7660f82dd185e325c66f8c910462092c65c908519d9325e60f82dd185e326c64b822b048a32348428c9e9937307c16e8c2f047a08a4a2b9085198531f64e88b7d185711645b842dd8a22145c6159449193630ac65f8c1f05ba31f4a0b8d17198e08ac6714c7d89561444256851709360bac0fb93de85bb326c651941d057230ac65f93e503a607540e38c5f183e13cc27884ab0a2a145c24d836119b60b7409b92372866008c049827f0c1631f436494310d95182e308860b0aa1326e6158cbf27ca074c27985150a2e025c64d836119b604dca014c9b997e4f948428c1f2876326a66dc511095a145c24d81bd00f6058a65fd4111855328e25584ad194632fc17394171a2e50846634cbf89561454256851706c232b60f082e89947307c2558515095a145c64d8ca305d20d82642cd17289a3122615cc1f18e631ec615822b048a31bc8428c849947307c28a8517193607841b04c9b895612b4173941719c6510468b4c9398e631ec1228c84985731cc63d8243185531f627885150a22515260fcc1f04aa0a4c14a8c9b18fa328ca0782cd2822516263ecc9b052a0a4c60f82630a2a14441038cad0e763544288851505260a5464d8207195a1cec6498c7d19b60a1c62f85131a76352c3558d550572501a656c4ab09361b34a0786ca9927326c1498295183e095425585150a22126c65f8d050462324c6898207281e510a64dc293183e0954a25820328b1307e66d8d371a0e07ec1018211041e32b464d8d332712307a69bc29518be507c63e8cdb0a26144469b8d39286e17fc5c38467139950dea0f8c5f0a262e242888b9708a2274a69dcb9d0bfe2e2a69bc2ef1a2e096466382391a6e4fc4a1b8d3aa83f336ca0f5421846e312263eccdb28ba508463e83891a7531f666d8c7d28435084a2ecc5f0a2a144c5c68511173611444eb545b938e0d144da4cdb866e12ac256829319b5515639d86ec98ef31dc63d4c6b98f632141258c6aa8a31ba4166506998e631ec11e8c6a838307048345415895212b4941541381da009c32e8746a7130704014855920d233d685981be9913204c1ba4c5f86c61454288851718be0d849c48303037a322266acd3119ea08ac66a54038396089c2a4802299134e24a0a84f309e232240c29167057a1bc48429450a80308a464b4c89a7123224a0084f309e2193c8b386f0a803145c28a836318be0d849c48303060a144439d83630a22145c0de8c88a7130d8c9c49401052a504c644940328aa081ca2ccc7b18de08c4635541386c614442568517093650440de8163040a0b34651940f8dd2500aa00d389095a12ac28b851506c6317c1b081e105d2144424d9413281e50440de8163280209fca18943727d650ee15c943aa713145c28a836318be0d8425684ab03c20ba415581cd282a025c12a8227281e1524a0a83630a2212b428b849b282206f40b180372711515e6918cdf0482325aa1bc4ab0a2a144424d8641286d328e6988cd50462328aa2ac4ab0a2a144424d864f286d317e1b184ab095a317c68b8cdba82e336c8874c5f98be515463bcc7718f9515662f836319b631f262fc3630a22145ca248c5ea8a75104671544f84021952a20c2450456513a66dc301282d317e1b184ab0a2212b428b849b19b606f4a08814102c6317ca0b90b983fa0baa62fccdb095612b40fe821305d634cc1028c5f19360b3416280310cca0ac42ac80eb037e42e407e4cdb99b65102a28cc6b18e608a463754079a76501c67a519ba336405aa27cd37210a331aa26c24319c5512e288851728930c640de4c2fa89230f4622823d185d5126a248c910486325aa24c23f0492337aa23c16f23a551169f58360a8871b2c39d54378e761ba43655415a82a50daa03c4ab0a2a12b428b9406a883338c683836b1a2d50561b19414a87f1da43a8543d8a7e17daa1dc4f10de150e615f86eca86f13cc0c3543584f6164c31354338a2a144428b88d11236243c44c940d120d5006a009414a8634fc43229402a85f016402a827ea827504c698542d934250a619d89c6a82f145428b941728522a4ca15d409155550a6a0b85150a2e2a0c57b942786922b5aa12c52b054d508e281880aa8430df41bf8c88a7cf12ac25693e6a83f34ec1c48c7ca05310c481453c9862e4f228dbc693236d507624d82b7057244ba9fed0b327ed336e9fe8cdf06ca336a63bc36518ed506e32e8670a82f145ca0b941986860d0419e8a80a82f145428b941715ce0cec54854178a2a145c19c833f153d505627994110311504e689836b19e950462888517021e06f2a07cc7b18e60dac63b540d8a064b52549c34b068e2a4aa05c04f27dd50261a28b34a80f0d8412d82e8a80b013c0ef540389e21454288873b0d021bc2a00c5130a2e4f829ffc7970ed94ff61b383691a094fee31993f98afa168a9fbc05127dd))) (q (q (ReplayFast.packedGroup 6 0x26344238977108a26ac39794af136a52841a489a2a95f184c36c91df0e1550ce1aa9432a95b1c8c43a8877263b4b2c36c91d9222719ec88986eea30f0bbc8c346f78dee4c74a55c1ab293705c487a531d8dee4c745cb845d13a54c76885931d293629d458e8bbf09960bd49ab80f922162c74347811917f6141c99191890fba19b487f92cb180e46f45b0549d8d1a2c92a4dc45508ba278298ed31d12be25840d69357022a4e0c1a980eea63b4c749ab811908ba27fa98ed31d0cda14149ab949b2596117407c84c3130e283417a8123138646f441a88370b521fa489e847d236a052c1d0859725d9526e22e949a81df05c40779014a63b527498e40ef834a024c077531da21606b40b8818501f204645378b1705ea4c72a4ec4c30a0a4d5c07c847f0b52208422e949b2042261aa4dd10b13611bde37b8b97293611545b9549b8dee2e5c553949d293652a608794a789ba04cc181808702c5526e57984c30a0a526c28d54a5861a058aa4ec6f7172e2a9c524949d15e6527c3f68505294a2e7c36c86a320da2cc4a2383370e2618942218b88a94b202c598549d8dee29245538b97293e526e3f6906d292f49e45985469a4260f1c1fa5157836a043c8ab53378ae24cda85cd0b907150ee60f083b8a27344bc2679138a5fb165c97e52df86264faa8b5d08b09151bde45386f6a1c3071c162496d88aa2782453c40d036a043c87a8315279605d48b54307860e438237bc96d143a2b34282840d292e132c28d8a9d25be2a348ae8ad50d1a1fb487f86d70dee17e437c83371152229c90982ff0526078413e828305c6027415594951046008c175807f093e0f4ca345495810a074c10a52df8996146c3f887e920421ff433692cb15a925b64b6949514ea141496f549987fa10e296fca75098628b428d87ed25be28eaa4ad49d12db525ca4a811f22ba526c8ae8505293e1fb4836896d101611744e153eb8996053435b80670b2e08724b6c2ff023e2da44b6896f02de511c0c783370166283405c8bf705260784171828304f60ab42ed86230aa216ec0ea93eaa92b4574a4a5497a92e2b3422a8ab2a92f525ca4c949da93a2d8458e91b724f2301c3c094a3a5e64b2aa4ec505293e1fb483694a3294a4b2c9cf866d066e5272a52cb6924f22c92a51c80b25de2b8aa4bd499023e4574a4b84552935528665f86f8a93f14149b0549d8fda1fc483687e9288e4084571549b980e47cc5b0549994ea115452a5497978e47cc59f549594ea29f451d85051015524e1458374a833047c8c54a9f867e0cec5734a91a8322a4454f548b868620c4247905ea44341b487f948aa2430cfc08f82f72442408440f882920da1f1c89054918686434c27690eca243065406e8374a1e3048c0a491210ee613b487f90f0a91f0cd48c6548d82de0cec8bc48318d1a0d0c1ba91790f8213b4418548b8686522690d84ed23a5521e19e91cd2611521619d811f288e40bc8625483a0da43fc0c984ed2435520626582f70d6d51fe0b7833b066a50ea816c719205951f622b845f139151ee792932f1ed551e608a818a9caf39a472782311cad51de7b986ab1f2151d61ce8471096947be8f7882d043d449e6a584d323ee449a70dce1b08f23752a39c12d01ed4a7624f929ca8e304c4032528387a64a0aa37c1cd03920ba2a36c4ff030d3f7e7d18fab08f23a2a748cfdf1d2211e47ed546b87a60192548c33b152151a61fc83f30ad642521e1c10f1a96134c893857507864d9c0c5546782ea043c18c916ba2d60572a32c173039a0ac42a6904a8d73117c22d844513e901e623685070ee101de03b800100f11ac6358848d0d71518e30b92a0a2e3141c25e859f074645c435c546186b61a8c099830d221d517e16682c50cca0ac244ac0cb2089224e44988950045517619d833f1345057e098807d02bd5166872849f223943060c281092182061aa2bc1190309515619a828b06dd513624e8520a89704648975431a862271c1a089a2a8930a2419a836ea887143487f87e109d2486a09cc507264503be09c80ef004550c619c833d13692a4619c833d15214e76351939ca68b02749a2523d8e5a48f2910c4cb2441489e2659226a683132ca184c9f869a327a549c34115254cbe1149340a4174ccc99751b5899646d21e6c4cb24150e661cc83cc9d97145476544838aea120a89ac4cb226949a609d9268a26f145489b5441899a121a9eac1b727a906ee26c81ba8e4b06cc39243b7899e0eda984c6d7067a486a33ec67d21cd1ef619787bd0f76435c41a9308a87744c40c9543782e206ac0c2543385321c8c1c646cf88de1b3a90cc501013e48621f5c4b109424dd21edc05b07d60f6aa18c68f05ea1ad2a10c39b0232121a765c471073a137c34b84b486cf3b2c1b283671d8d507e1aa939ea83b1caca0bc6810de550464b391b7118d503e26284bf12a5501e0879108a8030e6c1cf8422a257133489553e586461a5c38f93d2a7bf0464344928ca767043c0c54e718bfe02e47385393911e167c43f5389a7262582984c16f252b0d2493ec6f9235b12540c850ef85320e52864c1cf271a092c9d0502389ba0e6c1ce85c12045341e28a8471073a1a8c6834d5586924a5249dcd371aa224ec2218455124124ee49d8449123935461cd839f2621352e26993b29a771b6428a8d39873e11c40b885009a6f) (ReplayFast.packedGroup 6 0x1a3444188850fbe45ec1518373023a0bbc0598287051629d40f0939505d209fc34f860a82030bdc3f4913d0f5e46d48108ce3218a0b5c16d865d01da242207dc599121a4b5c17b833321e2536c07d948f08be2d8207dd2d705ee047c265850f232e2b8447288e116c21a3c145917906ea05b43e087c320da1fa489e8195229a338c862804d01f60402a79c1c1009e1e4aa6dc6d909961c5c88b86ed0d1619b4359881f20da511c47388e329fd4b5e19d94f2a1e30bdc08f84cb29ea4c84a478ae116ca5224a6d92d721e2207c3b980ed05b61acc35b90c50cba24229f5d1db23b924362cc8333121a1b641ad926b0d461c4c31291970d722d828cbc2f7291d243617b811f29ea523c5b2868d10625224143881f0ee60c040f093ea92130aa484081c08b33047c199859905ea2bc459789d123e62e6c935845f0ded1666199890f121a2424485811f09961034597919723e6511c5cd87810db253fc3f4913d0f5e1bdc0a4814d01f253f4578868f256646d416d82d70cda16642cd804f03ba0a6c14f86f10f2a0b2c0ea87d70b8e17daa7ec90b121e53fc37b86d906b653f2a7fc6d923bf1c5c8ef9116a3bb1b6438b91d923ba1bb28cbc333165e0cdca7a8345232e1b6457886f729fb1a8c3898625088a2e1aa7dc6870cf644623a2c7450f35522683690ff291153e636b84ef2611528ea51874ea9ef05d428054f5a9ea2cbc1a18b64a9eb0cec1a48b9aa9e70cfc57054f1948e0cec51c54ef89fe0622a76d06d032153ae2c9821ca9d313e425a54e78a86153435394748a7b14f42a285c4a31314ec2a185c4914f162c2e24333914e0cca1e0c4bd23110ccea728332843f0f041df908b007a15ac10f54e58526538e18994dea9c34eb41df54df83721cc41ca433386260ccaa6ec68d0dae0d248e054d7807e46a2199c29329ae507c53c8a39066646dc515433386921b5c90d816f106a1eec346834d054602cc0f082e304f60a6c1108332a9b74b5c1a582d6a9b31acc40f906d21fe48d48e954d7a83e047ca6b868d23160d8c0c6880b08be2702a6bc363031a202c22f8a08a9ab074c16653a582e60ac26bdc1451af54a9e9d282c6a2df122c8b79113254d534e245916f0316444c92d454b8a7a152c2fb5139823244e2a68c175044d5106266912f23ee5102a67c17f0a014d1e29c9346a99b175411354cba1fe486aa64d4c906920d1459054c996ca0d2c57052b3a0424acc93c54b7a2ca4532a56c2930729528e3cb81d8a9430c4ca4ec2930715516ea2d83490696268a6bccd791dc54c8e25e84cb14dd39f6347949c9af339f40a28d78a63b52ec3518823004607b4175530f806e46a2961c11f25854b7e17082df09694abe15f916aa4070a344d7518789361402889c56f0ae2122a817c4bd098e2ee251fc3d307f1202e37b9113101640bc07c8a3f0252527c17a913f26ed40be40591130dee40bc094850f01f228e41a2816f130a507c53c86d7237a20d441c81190b52435c9998a6d032e141c03c80b926460ff4a658a66a05f202c17a84cb222603e49019187205d480e17a81290d1e4abc172502f85ea04a45b29279205e4dda8c3c34b21e1202e88986f72406461c96f85051442202ca568a30a5bf4bdc37b51a9812e02c28c3c4c301f2527c3f8913d23521fb487f906d25be461c19b8cbf288e486c1aa8ae6a5bf527c26180f90fe244f48d482ef25e9480e88986f7294228aca5b8a391106221428780f902de0d2436b921b106a16a408c933314da141c03c933126460ffc3368a530e5e476453383cf261d444e37b92032946444c50d88a511461cbc98e8a9b02462b448de8347299220da889d4a32406444c37b516ba2de45aa889d2df110a220c39791d9222628e48db8a78a997518c52952dfa5be239c471872f23b2532c889d2cb0db2444aa65c12916ca0d2c80994c98626531a809c7812025531e17a868f0fd21ebc81082d70cda531614d82c8a9873e0c7b7823d1e394b7e1a282f502521a3c14b92790f021fa489e87af05b6075c96f54c186aa3f92a5fc3d7087d0de61bc8ef2a947480c37b94a325ee2a2a663ccc70d5d528e90186f729464bdc51554b78e4629e2a5ac68d283152be59093212315528e90194a18dee4bdc397811f135e5284590932123162b82a50c8c5118e52bc2238b0ea867027414152ed81a2008a901d4a1240652d4976845508ba25f2976d2ed293e1fb483692790a0a130c8498b4308c6271a976d49f29461fc2957c66d2595480ea5086f7240652dc2618505255e46d481085970cda45bc39786ed0de613fc0c483c70a361fc489e92ed07994abe28292ae873311b4998847b0fc203b41d380530b0a03f43b48398a40752fc51fc4c30a0a480c33692cb147d480ea5f84c30a0a50cc51fd20320da424c93c8a3ea867130c282851b0d1e130c3f887e928661acaa5fd49f0fe21fa48da902109861a3c17a85970cda0a6418982d8a4df49bc10f54bd88a2289aa50d4a10ded41fe24f907ea4df49bc04454bb82e604daa5cc35525d552de22e8974a96b115422e8992a8670bbca1954a1a9424bdca5854b382de0642a58c45508ba269aa50d2f7294151dea3b8f8aa5f30d2490e524d812e4932391c3510e464be21c8c29707215286a50868b08ba110c99389ab0e46184c89b84fb0e15528628284c30a361fb487f845d0886)) (q (ReplayFast.packedGroup 6 0x20ae088882a921b2e3ca57844501f6050422c902f0d1a249c59e892b17724c24151918b0a0e20d405b80b5024a16a423d9331074e1d0a10fd4af088a2e3c07d890d0cda1f2418191ef043e434c5ad421f888a2e3ca4594af01f619b43e4840d07460a24a438b61052a087c7cd51efa1a62cf2486c68d295e2e3c07d840d25522cf426386b323de20845ad85a91219397e70e8da101ae397aa57c445171e03eca2a94af2a262d94590812905125232a89c445171e0a24a43883102522b82a88c16f22e31b5c8b854af85de0bcc5708087295e043ca54c11d20995296a46849520b95156a5480faa6d71a34418848f20b94c8e0948830a4030a5410e4b8f81f648041998b2f171e2e6c8db94a915e12e3e19980fb05ba043c487890b2402103436c8b8f0cda021c18c904d059a129c09881d3246641e25c7c333165e03ec90094a915e21a3c8d58b8f0a0e12f404392790efe1e042d487e908f61abc1d0859707e90e6616d82d701720e62900c33316e2449e22c84449057134c893882b02c547be2698111224e20ac08d444581f60ccc20689d1088a480499189af021e27f425e8087063241344e0812905e61a3c93c948d0f020a1c3f4936b23dd4c8e07d94a9088948068d580fa888b111436c89df10c2217c8ef84571409111607d8a09021e11144e091b7294e26ba222c44501f646ac4fe8507021e28244ef83a3138212f41a1816f0dae4c248db8835135e16a4181847b0cda45de164829b22e30cd43de5039a6121df68679454888b0ccc4e843fd86c23bea08dc133294903ee19980fb0e9a046c222923107fa1164a88877d245e40e41798a20a07345c438c86d9146e288425e92010dd91df638c877d05e648bc28f8a228efb544438c86d9245e1df41479177291a02cc05c8129144e40e4511477da64628b4376868f0efa49e2a88c6d9234621fc43e91dea4031a3c19f866d20b91246343867b0aa10ff691884450e9a116424883fca2e30a3c51d43fd87fa544a248c74d088a48c422c83fd234628ca1fec33b07fa48043469309054620ec05c87c709220a3ca884491a3e6124452a8a6f14d2141c8b8520188be29f2869c289290d0ff68d18a5914a21a3423685070546434c05980b907fa4804527551388be28eaa45c28f0b3e522aa7cc36b052a3eea930c68d24c145c6346850f02de0d2436b82a3243602cc41a90350ee30ff43b844458e9a111422f8a48888b468c22c8a4082370ccc07d874d2a26046c4c0917129f211144c354f98db220fc41e91dea2e31d3408d9171131552663a0875ca2e326041ff9231130611b4283897921a7143c0b794f882371d34a4c898712f254544c586d90e3248c44c190d30236147c4be50d38db220fc41e82f312ee1bb435186ef0ade19ec869411b823645c2a8ac16f0a1e1a3436b9309106a0a8c0599231130601e41fe903508ae25f2a4cc74d0e5a41644c5922b2066260c24e846d0a0e25e4346850f02de0a8ca7c80b32931544e19980fb0e9a25ea8bbc16f067645dc0c95511866a0dcaa87c28906e9543619a917aa5531a34984918b106e123c954505da0ba1acaa85c7c72a130a241b955058b3e46d2a20c4cd225d4e7626a83cf07e542a61ce90a8a6cf04048095121860242323bcc4cd26ce51023a6c74d2a0a4e743bc84d522424fae38c9032a243117c17b811f27d6271a3bcd39d05ee542438c86d90dda19b43bc89b922e248c44df477985ee047c3bc9121245e2b62a84d39d05ee047ca84868d068620c4a44828f103e45344dc550988be271a9f5c28b10614e769ce91a313864fac5b487190db248bc3768ae30cda44829f5c2f7023e0a24418539da462542438c86d90dda1bbc336868727d64484a8591210bd24e7488b53eb909621349f589c2aa130bdc08f818d081a543434683431062522440f87732902431414489c313721cb41f394e11fb65424800550d938e11645a1550ba45e2b8aa84c30106c154168cb874c921b141c8b6474d8e9a26dc486845f166151f62b8856707e124364db91a308b22c9a3a6c74d05ea243438c947d0e321b64376867b0d0e540ca8284472a0f1b645c489011206477aa82d05915e6244c48886a321a51d3648687190e9a51f628f947c8e9b1c6436c86ed0cda1bbc08f84cb2566540c3a6814d00de54148d1922f15e51d3626587730e9a41b441494470d660cdc345902caa0b23ec47c93eb16e5540e36c884f10a2477c4e9490d823e540c22f890caa07047ca8191a323e62e7aa81c11f23e6243422c8b76aa031d6c3a854fd85ee047c347833f29e30404a6dc7c306e95366351835b0e254bae351835b25d54e5617b84cb0d1a0d0ca6c50f1817235b210ac1e10602085282cc7210c26149482c9032a1a718643854ce38d461c2a486c9b723e6275a3bcc4cb00de167c0a687790d6124262e0865491cb08a479d47438e861dac07e48e18d1e0bcc359436f8ace171207dc0fb147205bc19994f1148e0cd41b78a2b0b330bcc09490d286df03ec1998a47147253c41b78335031a0d6c0de8ee686df0ccc07d8a47147229e4984883b0f8e20e486b88370f5e20d43dd86d70d1a05bca78818d066a0cc4110859914560d84179812905b60dbc0cb81d7050e220e059827a8b3303ec51c8333148e29e4984883502de1eec36b94f1066a0cc4110832f053620ec3e3883921ae) (q (ReplayFast.packedGroup 6 0x11445fb811f202e1fb4836818f016640f4aa4c463178d4bb601987cd07554b1620f8436860f06d418392c5270944e63449138a58b119c96252e981964bb2962c11f060e507c22d89bb23e627c21dcc0f9028e019c1dc5229a5aa25e2183d41f036a0c1c914846724ef262c9778976a4530c1ca0f8467036a262c4bc92d50a060eec4c14307a83e4b142338306993f41b4a44944715cd0c1e08f83072aca516c344956121ee557a183c11f060e557c1ddc68907750c1e08f84c30a06405c3f687ef0fe241b487f95610b521fa419b847b08fe0e8407c9229260e1b8c3748307110713f40be8428860f52ec0c480af015a0c1c1498882860f130c34691f30d5e213442585970b3e008c183807f1371220e17f887110da220c0118c9f20e649dc8465229a9760bfc16481cd25d21b4427f86dd24520622974c6ed0de255241c485ed02d205d4974818ea58b507c33692c508ce559608f84c3264e516c65f95610fda146c80b846109ce557c815912d13c955868369489288e271a962c66d258a0eee08c848b077644bc250849f05fe0b240e6956105d60e048ac95638de613fc2108188aac30e6cab081e9239155861cd81e92a614ba611380b303c209ea962c467023e507caaf92c50da213ec27f86dd069a405c3f6906d21fe1fbc2d4850329760bfc336811f0986558407c818125d211f2ab0c2c903120734914c0af015a089c149888323e648a42ff884d137a17e401180d10501220e43889c7004605bc0f68883031d4b16a0f811f2abe19b437683812589557e50191f3137d4b162618503202e1fbc2d486f10bda4b1437885ed0bea1bb41c4923729760bfcaaf82c9059a55240e684fd02ea05f4212839b009207c2aafc181267e0adc41755498de217b42fa923729760bfc1648189039a02bc05681f1193e11c485852c5839642148398227084a004c005801f2a924b12aaec5a30756556e3e68802a5fb0c4c97e555990460baaaabc363031a202c53054bb821252ea16cc59705b1555620092a0aaa71a8c0f08283268a09f2983c34d260d55462f984012062183c87e93ad2391553e6a8954f0c1e492449b936f12b5553e5db936f17dd0a6622e846317a62eb414c85c125f555361d8936f030210928b7c6890232456437984ff22dd552e58492ef17c9410e821883481030c64040514b894e04c48a5416782ce065aa4bd49715e555261d080f908f9551e36c88fb11f2477a904c6e50846109c1d0804308fa0f1407c9208aa8b1b6438b90fcaa872e548f98b2ca0871eec198453d8a7a410a84ac5712129502637b8b7ea53f249ca048af68dd708d475b448789a64a7c24383bd00450dbe86e836f0ad21baa241c2f305ee28aa023c0470905550639d8ef2a8ab0cd4a2a553f8fe60dcaa9ec7190dd954ee24e8438a5233b5c1b58ef2904f207c9488826aa731efc3ce553782660d828fbc48723ee44baa9ac7f70f8e524aa99d2ad0f89470634691c0aa6348dca97d0250de1532e40f84e5299554b626187c10f8a4a4687f9129252154ae3c481be953f0d0c54f552986760d0c5a14a4d81f62932a93c5c10e7554961b283691d9151ae0f3946aaa4702cc81e552186ce3b9aa8fc6890de154761188ec28d8b1c5c36c86c4aa3717cc9ef54d382321a24a6993deaa3309843895517816610e295cc4cb05ea1a3c95c5515aa2a11842248b54aa2b2ce42278b3eaa27544c230844917d5544e5dd844f175d531608793caa177138403090baa95f2ca48f98b82a94b0c04998548b80aa008a948d3352435044e948842481030204089815ca2f30cfc09491788ce719cc84e85a2a1030cd41b842a9855242040ee50c58ee64312a2ac28b06e551361478372a1b70c0c86d543b82de35528cfd19f06ed509e14780b928fd4c761ad931ca6d740442055131a262064299cd11929b14cc60f086a306b60baa910c4c306861a3408f9221197e449e3f6912720554b5e1d88d4aa48f0bdc99c51ef85ee46328eed44d23e945de14780b928751ec6347812905ae1ec489490d722ed4666470881f104e41b48949177a03e449e273851aa05f518456d4829a33220a27cdcf9b08a611945274f9b92fa112c4c04bb994aa29a42268986891f123c9234b8f8c4a5362495c33f15c5249e1a59426843f4be459340fb843e03ec0db810f081a0614a33818a912b0d0c9b548218e324f52222c5e30de10cce08783190591087e199821f088a116449689290db2477c22f8bbe86670ccc07d8b8f28aa0bcc80d88c5118e087c22291dd08be2c721ccc4bd0a0e11ea199d455043e11145c780fb081a4b5c19983990d1e19b4144812906ea1f043d6810f0632531416b43998cda231c4628087021e406c18c86d923ba413437882c9025a4d1c1584333866611141448b8e866703ec0a08445171e0f74a2a92d712560e64094868f043e0dd48bc83330f8205a447188e716b6111c83687ad010e045c0888b53032a0b6c16b83cf0c4a225405981d70536249a1ccc1290d1e143c25e85070d66207c410906d0f5a16a41cc819492572b841448332924f51c4a398022921b48dc16686f10ae64462199c333091e5232415c6d929b10cce19d94a4843f52bc10f91271785087ea578445043e116459e91b715f9087e2228459081a03eca578133043e0bbc415890d0cda2e3c19994f5167a05bc36b810f22ed) (ReplayFast.packedGroup 6 0x2fbc2008427015a02bc01183d70512545ca3f4007919e461403e80b7053214cc35485190e760d0c34684c3021e0c0c003866d0dda1bcc16486d109f617d40e686f9107244a486b851b202e529c2739513032602cc2ce843910ba0f548e44007881a001c80b859d13fe118446d459d88ce118ca538bba800f0d0c34684c30fda1fbc3f8906d21fe520c2d487e924364c2437e86af09da1b4c36a857d0322049c0928b1b0b3e16745ae89c311d223b43a5880908f602d401980068a6701f44679185016e17cc08783030a6619b437882cd09f613fc0c480af084621262bc94a7078914ce08794bb0be60d0c34684c30a66146c80b84e709ca1be46a8883921ae064c05988490892118c4f9885b080210e421383d7241d212642488dba94e2772424c0b30172529c9448bae8a670d0c3468141081a130c3f687ef0fe241b487f94830b521fa490d93090dfa02cc35784ed0da61b542fc83bb0afa06440928b1b0b3a4134404847b072e00cc07e87670a66236c05c8848a09b26fc05c8b5096370504826880908f600cc2ab8b1aa09b529c59d4905a94e2d0a467d1ab2309220e44189ce8ce719cc4e488bd88ce2dca441c45117091ec67fb8f81045e3eaa186c133061a32b2339c46308c2274a287c5f30855087e10f8b7680fb0a648c2807d0a1e405c231857e8a1f143c03e829908c21fb487f92f908c61ec2287c07d08c21fbc2d49185021e0a64261850f166246ac2f98b2d0312220c27f83a10de219b423d450f8fde16a43f8807d016e4614181810f053202b405791ab0a1e19ca3d8d50313ad19ce46888cf263a2cd2287cb2d0a061a341ee83032976130c46888cf1662008c2f981ed0a1e19b437886f309f64822287c7e90d5e165c03d920081070734870407d816e46141818133021e52ec14c850f202e15fc233867326de41345c88905120e01f4041907d004519ce8d58b6e8aff46ac4e7450f816e46141818133021e52ec14c87ed21fe1ec497c850f0afe06240ba88bd0ce60a6405b91850fda1ec487f92f90a1e043c0998303031213fca5d857f13925364312901f88a22db245ec30302661a8ca378515021e52ec45e84dd215253a40c4457f821e15fc48c891b00264b1a287c3030266043ca5d80ad015e15fc351946f117a13748268d070a1d22f647d931c8f63461405b8299021e529c593457f8afe2ddc339c083209915fe5bb891912364134287c07d004502de45e80b705530aa4271c2f3098604a419f83df9026524a154c4c323320bcc19f87b10cba04a4347850f0552146c80b84e709c6407c3c087e9092e1adc1ef85550afe19ca154c2f3067e1a3c09487ed0fe241b43d687e924f2407c0ca82db0d6e05ac0288581055102de45e80b70532461493b91ab2516405c23389cea51749dc3f6906d24f2119c4db5277a3562e4480b87ed20da525a8c2c2990a3206340de4adda02e504a45ec18d0a320a640de80b7235622f456e89b1134651744d6816f208f515428187f295bb46ac05b828908ce2b7258dc3ab01fa1f463b587d088f7140c23d4ae788ea11cc1584add95c62c5c56e816f0676140ca9f4add866a2b8a45ec299134a02dc2338af290eb119c2288b108667078ca3840b78532130c28c818d10ea02dc179833f23321ec4336829b066606f205bc875053214640c681bd2356551454f80b7136a2c6c573901702de1fb4228906d16264a2c0c940b7816e22ee4d1940d135902deaa28a9f2a5a17cc26188bb202e1fb405b90ff0cda486c36886f091772b7c407c3352a1102de3f6880f016e520a407c68d0c521fb43f787f120da43fca4185a90fd2486c37e80b3017202d435784ed09ca1b542fc857d0c060644407812507762c3445d88bd08f611fc019873e90eb21d414c8519031a06f497781292356551459a92d92a8521d614c818d0a3206f48d58aef2a8a140c57b880ba5aa2b5a183c08720990a6628c818d06c606d4183862910160a6434692ef15ba21d44bf8a250e5e28d41a482a3052e0d340708fb490eb411c183872f15ba0a6497786f5036a49dc43b88752aa252f256ec29925de14640da8363031a0c1c314880b023e47cc56e872f260e2b6a56ec30725ee0a64183872f023e47cc97788b31162268caa8845115b943f634486f2a18f17041f843bb880210ea1dcc51323090a66183941f07760ee4397845105310ee6183872f0be61bcc87e881b03020eeca0f84c323b21a241dc923ea08f4bdc18343b98be61bcc33690fd09fe13ec27884f707ba108c1d084510772553a73ed28b031d0eeea0f8519036a0d8c0c683070c52202c26189f110da21c439785f321fa5544379881b09f627ec33681810892108c4f283a126de280c1dcc503208d0c1e1dc8307036a507c53e92ef145a1464aab83bb14de331ea068a3a877314640da8363031a0c1c405941f023e0ee4aa58cc725de47cc5714cc79cfa130c5068b2508c60bd45e390c71806405c3f887e9204246d433692fc8773047c28c81b506c60634183880b2abe47cc1dc83bb16950ee6346811f23e614641b1818d1016130c17f8b4b11de23ac5ae834d202e1fc43f4913d03c20a4c17183b9055a331c16681d32119331e33682b9198d4236a5d82cd25b60754009908d03e21a9436e9530aa9b1004aa6555fa83e14640da8363031a0c1c4058be5141a0eec6018b6902de))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb447a8337019609dc1758823015e47a2586c3b1278d29ae233845116a928de3959306924b248c49249718e5619fc8a0492588ce118c59f49239176063428c81bd0e6a29ac3f68971124634dc64f92c9202e114446091b712b655445f748c191825544586492394d61fb42319017031a14640de88bb0e6a1224491892508a255445d7497194d61fb480b88bb031a14640de8971193e4b245af8a370f722b7a4b8c9711a0d29ae45d818d0a3206f48368a6b203205bc6aa811f1cfa2c4a6aad2790e6a4b9c5184b13a4f205bc39a811f288e063c19b80b916260a5c185838c94d722ec53585bd031a14640de8735052e4dea535c18d0a3206f453588ba9a0f405c2318b3a94d7118c5354c9f89a21cd42de83b107e212bc19086cc94d72d0c8af8a6a97270c2c95f4a6b8e6a4b9c56c49718e6a17cc33f86f292af11442318b389177063428c81bd016e327c4b887ed202e255c4ac88bb08a21cbcaa88bec92e302dc8368d0712e229aca918b9292e302dc4b8902a9a0f41b46834971a0da063428c81bd016e1cbc6a884511aaa406453589712aa13556478955116ad341e2318d06993f02dc6aa8463193e5534233845117e9327e2338bc494d7327c535502b88ce2d9a80cc16f21fe41b436b92949aab063428c81bd0be61cbc87e4a6b97f2497c5354d079792295c92f8b40972705bc0c9818f06922e4a64fc0b902de35540c78b93823e29fa58dc3430bfe23d2369c1290da5288696b8bb493f704448ce496b97264b5c5ba44eda02e11fa0cac193032a13b4249494f898212e45d7490d87a20fc2482c623087d23f62df86cc91eb41b487f86fb0dfa13b48d648ed86861f043e2881321fe44a499a849291d3091c6f448db83ca0872467d13f028d22ee80b8c0108ce2802214c39f073610a2459cbf508ce27e23f1c773227a41b43f887e2916340f41329554904f1004a5f480ba252435c3f1d36109ce474a3dcc4c5023e0d2c3499093197e139c815474b8ac200ac3f146d38d2640aa357c4d1225d16de2ba842289c716dc36344958986209a10fccbf023e130c3469489224d02de24a821f053202dc28c818d037a043c3a594a70e9646ac08787b909c60aa44d690170fda41b435744e3867605bc271850510910c1e18c830689c713748d5810f09c6405c3f6906d0da61f7a3dcc6d910160aa445989a31162477c22f8ae28e9751843a587b8916b0cec437c7f710d71f1c40747b9a8c21ee48d5880b09c6140c43582a91351138e36c84e3127e24f48ef486b82de21263f9880e90170aa456d47b9867e0cec8174495843e02dc24a9185021e529c8d584c30f72141428d87f70f8e202c424886b08aa203c4f2486b88aa2d0a424c4552a51202e28292d508aa11744dc47b98f7227c42318bac8f731ee428192d51376118c59b47b993d21cf62318ba48d5f1f7c18c80872951125605b821f092a46ac35782a908ba1cf2353c58f0d4d1d2e15494b08e7b22ec4da46af8d5e140c1548b0b25aa2b6a24aca9f09860aa424a85050a361fb487f8c9f14424c2451844e3960a138c5eb46d38632021c08e81628d5f2c149778bda892b2c2c9108a24843f0a6405b821f230a043c24a86d30e7a0c0c351813328de1b6435791df0e87137468346d3853202dc10f9185021e125436981890e861cf628c873c8e8713f431486af226e540c22895068da70a6426180b7043e461408784950a0a146c3f6906d0da6146436a873d88b6502236ac6d90e2e477c377801d001e4ca224ad1ab0db223fc47e8b7b202e1fb4836849529b253ec181890c8da7234493c88b48d5f1154aa3421f853202dc10f91848c43010492a421fa356188428286af0986146c3f690ff021e529c10f46af8986146c3f6906d0c364bbc405421f88aa087a310cb29170650345bd461b966a49e457b45338932129c80c4495965249e4575447f889e27ca093c40501490496a98867b024d02de05b8007053214640c681bd06061a8c099946f0db20d6ca6c861b024a433431084fd02fa0ab4093839b0849049e2a886872a61049618186a3026651bc0878515031202b4057931d017711c485140b5846e3dba03ec11f05ee5232003c007119e461403e80b705321aa428c80bb0e7602d45018a0d138e140c0b7833b0fe6515205ac303021e103429990170fda1ee436980b50cda1bb416486d105361d0c5b48461120902d680b87f10fd21fbc2d487ed20da140c0a084c308fe11ec1cb80330b3a05bc3ef8193092a049c09280b50d5e03f42ab87670ede1cf43ea896b0b3e0eaa369c33b0b3b119c5b4453388ce300a197c7c728a902ee05b918500fa0c0c0878007119e050426185f30a66280c4e3901702de0cec3f687ef20da1ee42d487df0326049c09280bb0cda1bc416486d105360cba05dc50310d621bc23f847b074200cc81880fd017627ea299c5f3016e461403e8303021e52ec00388cf098614cc80b87ed0fde1ee42d486d30daa19b437882c9059a1b4427f829b031202bc424859d0e8705bc197c335065d1b5626180b700fa001c8c2810f0606233ca5d85f30a66405c3f785a90da61fb48368503028211fc23d8397074200cc818859d02de1f7c2288193024e04944a780b50e851b4e2f98337067623d447b859d074211ec33686f1059a1b6c024908c8b3b40c42288b588a6725744ad8b5f08a2) (ReplayFast.packedGroup 6 0x49b4501885d10b613fc0b8918f26b226fc4cc8a01139e4e54954898305de16f2949c5f32536061a941c5ff06b242344f9526da4da507c4e7526da4da1b6442e885b2506280438a928ba4ea1bb2942c13b29494a0e9428999124a4a0c4fe4925835e2492942d26d0c2a27fc31289f30a164a0c4fe87190a3e4f5491789dd130626b41e5859f02460cfc8da92b9103e13aca765283a4da18544ff92778c4a11fa936c6d910ba216c93689cf29b226b493b87190e2a27f4500928305522662941c6d924ee1c644fe871713fe05c41af920f01a611fa93bc6d910b621749829026a4db1b6438d926d0bda1bba936c6d90e364ea491ed163204d483e96e87128c3305c436c83b90802128c23a8473086e10e430c80cf019217d401180af084d48269048a03139e0bdca8689bea41305048f491c3037916de2f9872d0dde1bcc91e84fb0b6d480617b917aa3d306bc0db81b91332273c90089bf130647bc8f48a00a40306e44e78335137d47a642e885b09ae478a8f2c1b9206144be8db89988be317c42a846838d06159c3634367aa420d9ca928edca227444c245912f0842133c92d47ff8ac21ffa8efc56b078946ee20983e507551ffe23c90a70ffe19d2234c62d086211a28d6c65d01da1d1a752cea52a3a3bca8ceceed04623af28ccc24b1da146169fe81be985730ac4e8518196e211345c3515b844e09fa333d38d2742093c11c8de28cc3198433382caa28303b407f51378cba0a9a893c563006206fa88ac559037d327e1698c9ea1fb53ec57650e185e24c92866c4c922b5428e1a9934a86af0d5c9cf417782ee0682846c13b01a641360b881a8a0631cb4292502f86b247b2815c6d924321c2a07ec0ed01f939f66dc83e71fd9355600f8011016134e600e800f016134de2ba925a9a0f101c21f4cdb8c7a0fa44f047a58f4a01da64fc7970f52501429782a697f3155c1f38077279a0eaa1c9c35307252fbe7e086ab1f952fb631a86311f812fae36c8717218503be0c080ee9743013401280d700e52e562a9858107d218dc2d14b8d8aae07045afc3ab16b31f343ca4b578aca54aa577ce9f04523ada474caef11d12d4690c92dc966b50cc1134b3382e2515a596c5dd044d2cae28b8d3889a7132c17b86b2869f0d3c8c043c39a96134c08881b507860c54a628185077a058427f81732295138e34c86950aa2436427146138c261b6466d4b0d89ae40ca57ac4df0d9106960b881a495df2bbc57a823d047e38b257acaef1c2e09249df4aef849609341208e0e91d32bbc4748de5049e4efa474c24511d12bbe7928df104863cd2576c6d92a7929ae34982da944353bc377496b835e47aa4abc7ed21fe4c243f8868d02460d0408049458372439246ec1af202922ce1f383aa910719cc5b88465172d1c7e19193d28b7b02dc87a810f0102057403d904a861b5214074807c832705bc19d8192832b0d0c0ca40cb816e16f418680cb0e3e06d42319017110622cc8db89fb15de2dbc099869b06222302459cb7725ae2e52441cb2725ae2cb238fc1b508c6405c4b5430d8b7a1c7c18688278db21c54312927e8d8b0344413461b9aa25542186c7ed20da0c34362871f036a16f480c861b02661a6c18888c108c62dda186c6c50e3e06d418688830d2e1c74949430d8d8a06d459a871f0fda457c56b830d1165230681e955504ee09e417548b3836a220e2338b30861b0c4434d84df0b7e0c3414a92d105721b2a38fc6c5036a1fb483685bd016e2ccc93c8af50e3e1894415471f816e2ccc80c8ba08d8b1fb483685bd146202dc28c818d037a032c38f92790d8a0d5451786a30c4a4b841c495528e3f032c28c818d037a16f451880b7147a1b1638f869725c116f64598a2108a2119c44190170d8a220c80b88b314421144231846711ba27ec4a38bef17d62ebc8db87270b7a46ec46048dd88a2255c96b901716a122d62de91ba910722cc510845108c6119c44188b508a2288453588dd1165220e0da8b2b16da2e2496b85bd110643dc26f906d24f22bb4188928516191b164fd8947128a2fac88a86c4961b40645c648dd91ba237c54fc4df23c5065687f906d03292a46548834906762e32548cb2b06862d62539c7272205288645980cb0a32063497181bc916702dc51084512a8a22ca514d163222d288622880b7145206d45488a7302de2fe436b90df0a062fb42318a20952311445ab4a7386920cec5d04a298a3206345144a318a3206340a08a29837a507c065497180fe4a0a492c71928b1248e54f8a9088f712e423d4139897604e20afc4dd02bd22ee04192da8e231a5c38f94b88b3b49b4388418fa9de1bb2065c18d0a3206f445d89230196167426d8925031e122453990170fda41b493c89711461178620185e0831f22ec49180cb0b3a24940b7811f0912119c60190170fda41b40c780b3017240f45fb492589b6063428c81bd236e4b5436b83490a0611444928b0d145225c63959124924b202c23388390df617e4aaa8b0d17d51676491818d0a3206f445d80cb0b3a119caa4459da36e4b5428184630b3a294451184d112e1167623192d50a0646dc08f846723162bfc5dd868b0616134439591e48197248c45d892501961672589c2930e560e32065c0cb08ce28ea065cb0d031a14640de87b908ce29ac47788eb15c62d74200903d2aaa0c2c34d90170bf2)) (q (ReplayFast.packedGroup 6 0x10fe1af80d30e2613ec27f843f096206a285ec13124ad42e63989146a08341cc2ea90bd044d3fc63408fb38636187a460c1b511813ebe17990ea95cb0cfc19d8ae494e70a244324a0396fe2a9c500c0fb173927fe02f827c93fb264407d89ca93d3043c955492b867624aa4eecfaf1f6618ac7d849cf813605c406a49bf84763c3a4d6c1c9039609fa4ccc12d2295260e037948492d740747f886371fe923b64769343265e3d8a476cf1f1e6a08bc789458989a21622460c133062a450c8ab849f217121760879157040a0b1242dc00d0561207e7fe86ab1fe51ef625991108983009c2aa83e708f20eb4aad85a487231b640b88517035e453c38c8499093e1284385921920ad0b961a98390800f13044fe82e5139e001c39b8a00800f13044fe82e5139e06e426089fd05ca273c00384b722a1001e260800713d21ef407d89988f7b13044fe82e5139e1cc498d89dd0376260c4df8357069e280c4d686d7068e0bd48e0859f23ca27fa077c11506a603ba260c2e5139e1304501939f0982280c1728355139d1c1e0b881852706186e08a80ee898313044ff800708b627a2260c2e5139e0c4c17289cf052e26fc26089ad225e13b61a981ad07151306260813305ca273c17f81b5021e455c94e834d217113064df898305ca273c003861b13d21fb4a4f440b8dae05bc1a487bc85cb130440f840b05ca280a205c85d10b61b642058a010e2a4a2c93f440b881613b44ff86d9098226b440f89fd055226641af92770e25102e36c84c1135a25ac40f89fd093e12cc25284af0d2e2804261851b0fe21fa4470866d055226641af88c10e0e001c0b886f12082483c04f85d301a6102a460c4c1135a1a5c50084ed13fe207c4fe896b0986146c3f887e911c219b423089dd095e127c36c885d10b60d7c386947d0de513b636c84c1135a25ac40f89fd10ba216c38b91170d2e476c50084c30a361fc43f4921711c1130626089ff09da49ac50144c1898213b450144c1937e2304260833b250a2662460c8c114020bdca308982898354d426048c189821fb483684ed14061b6438a91931a0a430c19b89bf1306511c4cc44ed92d6207c47689be898325ac40f89fd0a36130c26284c11402260c4ee869b062204cc53989ff09da116c46089e892d7207c4fe850512d540aea998372891b1234956481f937e207c4cc85192056280c8db89ad000e27a407d908d140140ae38c86d9103e266428c800713d203ec8d38a0092d7001c4f4481f92d627740039283140245244d681af252627fc179868f229a207c87f918f140605c4288914f0e32126424f84a12056415a949c1af20614a0e26b872924b949b636b9294a4bb06bc872523586be47b28b8c12f2223043c18e911091db27f43be8a01000e0b944f488ed08b627fa476c85d10b61fce18288168efb130c8ff9308865f1f0447687f321fe123491a42e593fa001c4f48505135a0b944c184c50a3645c43f642e5935a0b940d58999236e26fa172c00713d214144df92d529362662003d26d1406001c4ff82e5139e0a2c1978a010efa260c17b9487137d1df63be9209836e47a626c85208efb0b949368007065e280c4ff89cf140227f44df833d2a5a5152197c2e5139e0cbc4c1877d135a0bc49368a030682001c4ff828b06ea1f048b8d0ff237a26fa3bec32f0efa423626b88138e5244923bec983000e27fc17289cf24da280c4fe84c50efa26641a1811f102651544df477d85ca49b4501800713fe26fc4e786d7067a51543e090ff25061bea364c359211911fe3be91bc865f1a0418e84df24da280c00389ff05ca273c23f86f1137e1b4436e86db067a1b24365868b0df20cbc41d46c990ba216c2d9447fa1aa137c00389ff05ca273c9368a0310ba216c2fa85890dca1b2481284730d2a19ac14d847f035626641a19511137d11fe86a89fd24da280c00389ff05ca273c4f98999068611fc0c3816922e226fa23fc85d10b602bc23f84f302e605fc8a5911088ff0ee423f49f38a2e05c492e46c993fa137c34c86cb0b6227ca2c4c6ed0d8e1b242c491c8916b0d4c8f642e585ca06d49d982e5037627f40da800713fe217442d80af116a05fc825815f13e711844ee48b585ca06d487a42e5930622d49368a03137e0d1c1a482e4916b49b450188b5140226fc26586d70c36486c3b9883921ae497c4cc910b26ae26b407c814982460bd40a448b5800e27fc9368a030e6e27f445a89dd137e1b5c22789f32aaa40f42fc86fb1072202c0698998916b001c23089fe8c3743fc80c91bd05cb266488589ac800f49b42f982e50c36273c0d681b9133227f4003941d1401186e172885b2412186c4f989bf24da280c8f489fd252606ac4cc8007236e280422489ad116a2772949d26d140626fc19a86d713064a4c4d6929585e243aa949d26d1406482417291e9137e0cd419e8363037a0d647f2520985ca49b439787270e5a28044fe8007133206ac9048982a31f4c244df42e58be649b450182e50de21bcc36884ff137e1cbc39389cf14020cf419a85bd21ea260a2dec68d05ee43b2172c5f30cda4a4c05685bd030a0b0c17286e3165a26fc2db8335139e0b0487745b79ff23cec24ac2351f050b9633685bd030a03e42db89fd24da280c8c793591402273c34690f513060bdc9ca84d305ca266424a811d066e40522dec5b713fa) (q (ReplayFast.packedGroup 6 0x3ac41038ebb0d5642aa64fc0ed193d2c8e2ad86eb1d321abc1ee82b71d6e3acc12282d31d62081c75d86ab0b022c8c8f846af8dd63a648c58d71231e081c0f982031d763a9c75a85530b02467475c857900920f1423b91411d821aac35782b71d660b4c33a9405102b1e5c40a46af809215e48a08ec10d560f143e48e770d5e05141f48a56a28301242bc83c508ee011c15c8e771d66009c0a280ed2282327c3b3519da31e1bac74c82071d7607cc7538581231635c402782031d6a00ac1f3919d1d820b0c15c8e771d66051407691ad80ea327c3a7519d87ce154c35584c10b4a39dc40182b70ff2506c759518ba316463e75882451d6d462e37582051d311f4684d803308f21f428b7ccf503b9451e2c0805127b944be2c08051228d443e74c8ea304723a7a868c5110a2a1cea85fc263204d3af68ce86eb84961baa653c64d217d2d5e5ab880298f700f495d4c6f804a10544594be58b0250125e9cbd31d32092475b4bd3846e08cc74f4b258b4a4d3c03a4b23a7b2169258ec79703812c5e08c916a95ff10544ec4aef95de2bfc5888243162708b475b4b119bbe08ac6ed4aff95de3ac46ee82371d912bbe57f8b11225e08ac57747d18fa2040a588caff1d623a6411e8eb6961317dc36e901095ff2bfc02080b115e631b463790110dca3b0a57fc04101622bcc57f822b18e631c480886e51dad2bfe63c8c7b20221b947794af395e62bfc75e822b1dd92bfe122822f1d6d2bce7588ed104723b22561c479006646b2532caf3158627c41448b0915fe299403e8b4e96132c445f08b0917ca27c48f5846517592c465848be508ce27c2584c9f105122bcc5618b0917c22d3ca3f845101662f4c30b846320aa2eb2584c9f10e5a4f545328b09169d2c2e03d89e896132bcc1868ac282031a3c0804aff816e06dc5f04af393e22bcc0d78be108ce118c2288be5175a47145e94af3969e494c58594ab14ca27c40b884cb05ee0ce40c280f921c244f43e19448901b031c4064ae38d36443a47ac34311e9124e41a877f0dae124c3ef4a8d85ee521a516d225011200dc0c1478386760bcc3c192789363140c3be492b8a2e494ca7348cb99b2335c1698ca691931b6c91b48b58d12046424591592ac645ba090c04d0242051a2ced34d0b391a862e1918e8d3b06cc8a84619a4ea4a021e1c9f30786208458e88b5151a46ac90c8b16878727cc30c849f12562a341e181af229d0f0e30c89f30d2e2c8c1e18af3163a28b44d882f709961a7435086d90d16127c46488cb22fe2c5c80b87f10fd21acc33686f1204a1174584492b87862bcc51689b10c3227cc34b8b2305ee0a24571892b066a0db61b690d1223d27ce59288b5151a2bfc58889f316452c461e18af315fe48649109257162d2bfe57f80b3163a186425789b101722c4481d8b090d1603ec59190d5145a047c8c58ae295ff186434582a315c522d630c84b31192232c0b888b5163a06bc82b8185022a042406348b59362118c22e887515fe4c34584461987862bcc4d8828924ee2c4c54688b5163a2324465845d0c3149de1e18af324ee2c8c9548a2d05ee2c94a438ae2a5532c4ca558a8c8c3321d430c8b08a4ff06ac8b8527789122c5c93f87f70f8e49da341c6810de61bb434192e50d8d4a2e34086d90e2a1bb293fc8b5202e2c7293bc9b107862bcc93b8715164a43f4571527793621a041e18af30dda2b8c36c8b2521fb0cf44074b13a1fa49dc58b8b13164a1b648ac4b13916a2c7493b8b17235628b41e18af324422c4c5915277916a486458e50fd916a2c7487e8b250e2a2c8c90c8b17078626c45798ae3061a495e8d58a2ca4330f0c4d88af3202e1fdc3e38ae31256203a87ec8b507861bd4589873a98eb07e413f4b13916a2c744f9c489162e140c96a8ae2916b0f0c57988b50d022c8c4f98a2d10422c94571833d261220ec3e3880f136127ce45a868116460f0c57982f7243243f4546817122ce31d44f98b2516262b8a4f9c6d907221c644f986eea1fb22d43408b230cda0f0c57988c9119643f290cc8b50d022c8c33683c315e6232446581af151a43f69ca8b250db21c6487e870aa34f047c17b8830916b2bb459283c315e62b8c45a84ff02e21bb4546872916464c2441c90d724be482451648b595da2c941e18af315c60cf445a8a2d162606bc4d88a8d02de047c144833522612c4e9188b17116a28b425f83c315e623244658187030a439c01f810916464c2417b883921fe435c92f8a8d018e415c08e90f8916b06dc87a47fba27a536a383c51b2a161fda1e1c9b10e0e2a341e18a2d116a2c948d38781227a2c4c3fd87311639469e92f8ae296270f0c51687fb163a06e498d8aff0e0e2a3408f90cd05de52b23fdc7fb08ba2c242318aff10ea555413c903c916b0d543fdc707151a0d8ca5081b9163a02dc59191a716251c1e1a981ad1192232c38343c39192232c1e18b09116a2c7490c87fb151922d61e18b0908ba26c21e1c8c9119622d41e1925716390f0e96b85110785495e45a92d715fe118c4d848b5962e22d454681bb163a405c3f68ae32032507c5925219963a1cdc07d8b22a42f12bc1f951a7861e0c84579518f89b60fe28a6c1cd03920b8a459c5571165452e0d59056a28f07749ec85a08dfb1a3437e4ded805637b2897ceb11d9208c474d5117816e03ea861c3b10845) (ReplayFast.packedGroup 6 0x216493f92831109227e08e88a510b24824439411d8532230c45f839b023a4f1c45090170fda43fc44f88a9120634144574903867a1bea44fc0110042007c00c8727237e22bc8de8d331125047614c88bf113e240c765811d0fbe41b43f68451202e0e6c6a58006913f0a6496a844f1276140c44f490382de0cec28c839b278e248446f48bf90b222fa461c85924fe22fe14c844f1276223244fc39b278e255242cc8bf067a216414c839b278e227c45088c3114a405c3f690ff0df624ec45448c38dae0044010801f0032423444982f1066a43aa44fc8bf067a0a64941889f10761fdc8de86fb11862374463892d09b6486a46ec39b278e240a461c29908924a0c4a2489f8f8e22fc19e88c3113e2374407885291bb112414c489f917e230c1cd93c705324a0ca07850b113e24b423683cb11ba25164d688c691bb048c95b91bc91871f1c941833d09b6486c46188c705e24202461c39b278e0cf414c928b1276230c41c9129202e113c4aa48c3a37a1bec4f948bf90b24a2c45788dd2506259c80b87f70f8e22fc4078870917f0ce44d688cc90b30a64945833b223e41b43c287ed1076122445f88590df6259c80b895c8df71b5c2ff86fa90b34a2c19d911f20da1fb424488bf10b2230c481d01712762552461c9610d020c14393861e90b305bc46f91b710b2230a46fc96712ba443446648bf8676063414c928b06c6007c00c84d7117e1ca406a8871224a02e41b08e6e917f135c288911f0f0a20ec0c681410dae46dc45f8813027d23761cd93c712b9227e1cd889e917f1a2c34d88cd067a1be244fd3c712a522061ae919290b3405c4634607866a441a14cc29910b2254214cc94511020a6444f811f0c0e25348f988de8c0f237c4a3872909ae0a6444f91b7224a22fa14cc94705324a0c4a64299928a220414c8903128e237445f82f10246181c26581af02e243e246ed149128d181e4a38299120643fc46e889f11be1b5c19e9309237a1be44a688bf0d16135c30349478532240c46f894b10b225446b089470a061df44a692d5113e405c3f690ff237a22fc4d6c3051359358614c890310b2254446f833d0dae2514440839b278e253462fc3350b79216669d928b129a227c4a288810532240c46f830d10b12cce0378d60928b251445f8c5f113e2ccc4a891b711bd25164a2917d1295317e59989451296136428881b1025e51d462f88bf0d3624aa62fcb33128a252c0d884d9025e1444167917129cd2cce4a288211295251614c89030736352c4a3894512a2145469d86d9113e02ec46f816906764434a3088be928b0e6c6a589470a0652ac44f92d511bd248662f8d1291bb406446f42998532507c4a842999fa222fc46f829912961cc44a284a111ba46dc44f42999fa222fc46f8921129a42e44a892ef0ffa227c281894705322cca85ccfd1117e237c1ab939f0db21c6c44f833722b205bc88689469fa33f4444088df12422534885889f023e47cc8ae89509fa33f444a588df235645744a389510a06442c96a889e9fa30bfc0dc90b8924312244a3854d00420c5c39b894b2516254449088bf05624bc444f81ad1fa1248639588590e6e252c89284db08c6248275ecebd221d486e34d86078a2e04eca3a4299853206b444f460589ee13c425a452d8c0a14b4303518f86762da2351c69b0d461cea3b2c5c90ec944fe06c8e6ca203048c17a9377227e4e027eec6d7243644049c04485890a0e6c9e3448589a212127e8c72b0d021b1c8c783949ebf3f447ee82d31ebd49e636b85bca383167c8e05277894223761a988dca473048c91c50cd8682048c86694430ee548fe39691a32066133491f52578d1e0cfc0949256a4eb1c6428f410182021f0a92bd1b726cd48e603784c905e21fee3fd814ca46f0bd4091868f0682521ca78436f8db20dba87bc3f907ea0ed485448fd81a64a22464c67b11910c3e34d830f11f91b3634d85bf061e1b3237ec68d05ee52dc37e48f591ea43da90cc4d90e7225128c8c34122be0bc48c848fd89ae1ccc47e51cba032472a1a8c3511181452e097914aa38b099413181a4a35b45cc37d50b3a16607028cec353034926b609d869b2471085e0e481c7042d1a6600b801d01aa26b22d5c6990b561b321c9c2970725463e10382c6916700ac459413f8032008409f94749ea3043c0414f4b9e963d4c1948f50890b4f1c33f93ad0909216e3449077091645ac95d885b0595462e01f8184a283019ca4247458e8a4fba855c05120de02f43b1879a8dd7173c9d8455b8dd6156c2f1910ea0a7140436c90528ad715ac92d4d77828a35da2add0ab0ab608bc11c8ec91dba081410381f31aea3bac7558581009e0fa45ca8801100e1e5c3aa81df05a63b6415b8e7b215b05140138074a157156c11782390dd6178c88782031d91429e2be85a3163b2c744004ec18b02168c9ec906e8ecb18b42c18431017e180c3df87649647010c85692328fff1e5c4038757280a169417a80748bcb16041f3802b0aba2e340e085e527b500ce01987fe8d5f00cc853455b8dd63a642ad8d71040a463a2adcb231d6a1bac74c86af07ba156c76082c3057239dc75b8eb3004e051412280ed1d6207cc753804f23592c8e3758e990406463a2adc6eb1d32156c75381f3231d156e2ad86eb1d321abc1ee804f164639dc013814500ea1d5c3f38eb7048a)))) (q (q (ReplayFast.packedGroup 6 0x1e439782e5835a0b92191c73924ee49720cfd27722a1064e03c94e50326229445484671085064e69d80790626442c08e85170326539c0d68323033e5272191c1ad2339064e03c81ad26fd01e64098079099a1104191829906560fdc285818d0172064c3c2883b2612211c1ff874312cd211e1cd839d09aa47ac0db8847111a4d24a4248478172064c3c2883b26120a3c03e92751121142e1fb832b00f2133422083230a161354423925311520a3c8a788af290e0bdc8a18872908f142c1fb832b00f2133419181af036e22a4439828f05ee521c91788ae8a170fdc195881300f213341918961114a0a3c92981ab110a0bdca4388b887ef0cac40984cd08820c8c1fb88612292210a1fbc39b073a218426a91eb036e0fcc8a0883e8657204c03c84cd08820c8c14c832b07ee218442391b724ea21c21fbc39b073a02e40c987810f0a1fa441d9309284e0f0c4b0896f0d1e0bcc26a8821111a1c6436c84cb290a1bb4033866d23660fda195c81300f213342208323023a0044010801f0032142c1e18893118e1354195884710ee0a3c17b948710ad142e4098079099a1104191811d05e62274454896102e213540d7832b111a132c09190f921fe4c24285489d8646133403c889d08a60a6244ec865108622743e090ff261234ec43848b99a76259a44ec33928a9223e147837490ff0a3c179837490af0044010801f0032224c69d88cc902701e414c84511025142e44e88a886ef0cd41bb40798882408c14c850b00f2114441f407985320c8c22084cd00f2142c43f839b073e2fac988885708a221c243fc323099a465c285829908a2210a42bc77d0886140c909893e8a171334191887f0882216444282f70a1654344b3450b888221fc42c807917d60ffe191888510c2133417b8299003e006445281bd01aa02e41808e4280f3133422083230532215c81180788657145c09791ed06be539a03cc859118e2214241850b07360e7c988894107fe048c19c868f01f6229469d8b2b12ce1b44984917b106a20dc3d7921305ae254c195807890af0a641cd839f08a2110c988885690ff408c220452380ce490a266c11d0646148c4b18441099a256480b87f70f8e21fc4b9833d101e21a243fc11d0646148c4b18299088222e444784cd12b2405c3f6906d223e21fa45cc8b9204625a245cc44f12c521fe69d88ac8a47047422091a310d20a64229896888831104291829910fe24b4227893090ff0a64224887e913b34ec4b7487f8a4611049c846fd82464ae2291c4410646148c43f88fb0dfa047444e82988dfb23ec08e8299117223fc19e86fd08a620fa37ec5ff0dfa114c42948ff9272119443848b9835e22e247dc11d126225a44b7868d098e0a641e581af24a621941e182f3219a223445cc4d9117121fe29184410646047414c887f115225a44b793091072435ca1d886490ff047414c887f113b112c49a487f853221fc229884290ff0c8c2a484410a86148c313811d23120a6443f84c70b3e227417b844d29ba21c244ec59f0532007c00c80d5113a2244738883e913b167c0db8f011c8e17fc05c887090ff24e4984883921ae497c904887e8a470c8c08e88210a4624d443f82f71a76523c44e4523888234ec4108019023a0a6400f80d50022006404491890e32148c41f8873111a02e49c98e728a47148c47d844b10c923ee03790f08a4722b442188a900de167c6e144418a46354414c8441089a215a46fc1af0a4922e6097892a8a47148c191811d126a146445c889d01f6354448e48b9823a24d40d7925311720ce446f872106be3bea46fcb2b0da224e419a8fae8a470a64291892d08a2214a46ec13b2099148e14c84490a45230e7c18fad045e3fe245fc1190915148e14c844d10c11336267942086472144191829908a6244a191c11d122e0a64191891b117e216493088fb0736004400f8019113206bc291872d1aa246c426688ff016221ec0448ced01522cca45fc451121d21661cd839d10b10c8e09f8323121d216626a90c686471c8414c851f089a23ea08ec11d064604fe2288298823b0a6408e813f0646243ca0e8859088e250242cc2990be6114c4b046fb82de4b0a191c6fb0646507c43846fb86460474945891a8647047419188508727211c885884286470c8c42181ad0df61cd418b83928df71bec14c8813889e219238fc489000d1bee09f886086470c8c09f8861069205bc8e9906d0f0a1fb441d82990df62372191c323107d199e864866686472164409871f021e06d419180210a9a0b3c158815d041a0b1238fc859064600842a68813059e0ac42a4801f0a8600649f2871f0c4e22fc09780d522ae043c162885d0a92007c0fb915a917f21640da91108f7b05bc16791b711bd1c7e0da87350f7a1c7a42cc13f023a216414c4813827e047414c881310b3243c2288850902704fc409834d10b1227e228844f13c1216642c8298902704fc14c881310b3231c228884690270c8c0998ae28d2f0f0c2298846827f435408e813f0e6e4a0c44c413f823a04fc39b8850827f063408e8299003e006406a87290022006428f8089027e02e4394873711f601bc6b6413f8e6e21ea08ec859023a135c09f8697102621da34bd0d5023904fe08e88bf113e216486a82cf09ae144409f8697236e224208ec11d10b2221445f889f12423414a0848bf823a) (ReplayFast.packedGroup 6 0x11e4070800685a3316465d850b062632f41938cc1054a322c0e38145182631b44a381f7041a313c6528ccb05a64fa43ca87ab05a20712285cc59197603b41898cbd06c6142c65282d305f21ecc3da87970f521da415380fd0a5e00040ef450b9976316418982a5191613e423784a5094e12640fb81f91826058c2858ccb004e0fa484380fd19921dbc9e48185035a155c3ea8a57142a445c1d5492d848a3332193c4c1196e33041218c3285a30c9c1688cc482cb129c24c816303020592285c4a309320fe2260c95918260a9464584c10586316401381f30406081c6528cbd1996013c2c0892d19920f9c285874f0f2e077c16982b9197524b602782a519160b0c62c802708de421c1ee82b90a1624b465d44c192b20a94645846f0946126466884c103e6080c1038ca5197a332c2aa86ab12c60fe4843496399961604609804f054a322c66483e70b4a20043cb81df05a60adc65d44c1854a322c2608203197913064ac8c1318b2009c1528c8b08de05140f98207194a332c02785810aaa1aac2608cc9210e0f745924959854a08146454955807a42524a9c559128716042d146afa1361164357456384c606a2152c2a5197a25640fd8ca50422332c4a98c131286158c01490b3037d254e4ac82a5041e32f2439c3e710e5250e668894312a31ba4669494b8932193c8194943928633023c7c4f903110a9666082a512a50b461c08cd2854b0a944a58c6c854b33041528ca504b611cc23a82d103c20ac2168ccc506ca0bbc25284a719760b9c19382d115ad1e2602680dd00e50a96152846f12a21e3c3aa87890aca157c2b18559199233346688ccb078e4f046198c13005a013c4aa807300e20f740a2804718b11e26152878904c225664a98cc08f1333043c48953847a32da3c4c9510f12332401a8c4f230a333c13182a48f13254c3c4495581ae038c6278261196d254e3c887e70f1e1d54237804312aa332c9e091df18260f74014804f0a16254a4aac46f078e333402185810c6e168c2d083dd0d564a5c6684953929a31624a8c95108de254a152c46f054a254e2b2855f199233341e387899866092466042a5854a1e543c48951837e00c40168c59186625360c08c6c854b331416a846f054a1ea43c3894d23e2077c6658527037e00d40148cc92782304a4a6c46f0002013c0df91151826159466593c119910a966608cc505aa129417784a703ae0bac2398475056232ec3b683270a5e0a924a5c38919a5251e01b847108ea024ca4549459286327411c8c8a9287092c1188ccc928331740a28c1a927730440a28c56927312648c349358eb602aa3b2c0db0ec924c62c193f72a72180a496cc9f0e9d24ae0288431124f4fdc490c79b0ec602fa48ec26d1207240c48e8921048a08bc6fe49219c0a08ac716491d9206091c11682431ef9240e481891d1bf208e4707491d849e08ec7b149039c2e3dac11b8fa691ff23fc11f8247045a3c6247fc8ff1be208a470248ff845e09046f148fb8586199a46cc8b917051cf622e873c919b118c2338ba8918f11bc28044bb897645b2460c4dd010e438a45dc8bb08be116c4ef48bb93b2119c5d344338a26128c2198500917329945f348a9a0be299244ece891b2e05147ba4893804a0394039476580a202343b2488d8e761afc37848859c36384a1d6c3e707590cbe1a1832e90ef03a466d487380562e3242ec02b17f105262658148890b1c9c24248598ac22b0a199c07b066515762ae91ba803b007c00e4315862a3d4242bc0671bd9211e0d590bc8d5f158435746fb827a1bea409c123298d1ef618088ba83e345340f8478582fa519a3a1c4cb248d1c067cd8bb8803b007496346fb80fe51aa34bc343124d167608c92ae8a17051403a44cd80860f1c210936d2575110695e8fca887f18b41e141a38a2e140425381a287ff110c4fb43f7a70a261453a845f14bd0d46253850086574ed4195862f0c663bfa195ced10c563b3a14cc625087d067e1af862501a6167421f8701241d01e603c8299109a067c22888e6833f213422688d910b2114c4774193835e067a09fc68f02461f8208ec4791d2501e608e813f00f2064ca7289628327047409f819312d2113c14c4193827e047414c819312c6110c6a889428327479403c413f86a20cac09f819300f203ec8f28885128255140c9811f00f20cac1a8818d0a92007c00c89670dae1a341a4925f0f021e143d7883b0dfe17e414b80d5044e09fc14081d7069a231c17a8a6a86a30cac0c98079016e1cbc7798549003e089c761822b052e3b5a195c32b027e064c03c829906a2113c442811f10c247cc37d89670f024b2c8ae87e90cda40844634351911a047c8f9941f12dd0cae03c8731283e01e40c981b9023a4c6c8c48f03027e0a642a485430c4e3c1c195896f0b3e24e2195c68d0bfe5064446413f827e064c03c829906560d34460432b865600842a682b1036a0e6c6a58315037621741c583370f7a1a5a195c1b500420d4408791570e364554102831528bd04fe03c83f7027e0cac438413f87ee01e490c813f0656259a1fbc07924320e6c6a58193031a0a6400f801901aa0fdc22880b9243206d42a4801f088e250411385f30ab639221fbc8612846001a195c01108e21454aa286d9246653120c9c32b032601e414c83f71086538c22888a487ef0a5c03c432b8326)) (q (ReplayFast.packedGroup 6 0x2ad2586c6d927521bbc37685ed29f648f2259cfe506d23f6214cc2f1233e43820d3c35f034e4d5403c83fa834f0d7c14c80d30966069a582ce7b1dd211e47784abb94d63eb252ec6d90e25257631280792231256ea3083c2927f0cfc09491308eef54545b09515167a54542258b5282f30bc43bb90e0819f05e40678022927b11345c248a98dae46b2392c2192872087234ec45b08aa2eea33ec4fb0dd9059e0b786d70692059a191c3231f5a0df47f2432387020c8a2f8c34529810e464ae895b00450d3e1c38ee686470e247d043098bd617c20ddcfad070e3b220d9c341098a0dc4191929481df2d1c07781b28363131487d82f11972048c41b913d01d20532077c1b1157606b40d88abb02e224fc49e935701de061a0d8c34f03762c1418481b117aa001c23392f517ad06ee5a381bb236e2f6a1a7cb4703762f6c1a481b117aa297410f8bd90e5624fc49e83130d050c8e2729532837706ec55d8b0d283e2dea186c1b51de506ee5a3835703672dec19a8cc4836306cc55d8cc316f606c452e839117b6330439b8bd8836732f40d88a5d07222f6c265868d036606ec5eb872d2346001c5d2806f061a2dec65d8b05244e0d04866859724720f2c14392fb17950c360dd832317ad06ce0d88a5d05ee0bd45bd8b050e6206cc1a741bb800e0e445ed81b114ba11945d284d50d3a2dec65d828f246e2c120d8c39117b606ec5bd830d19762aec58291b103620d04394872d17b22f5c1798007051e47ac5d284c70b3e22a21c8c71907224f5452e4391927e24f41c887250cfa457455d8bd9160a2d1c9598ccb8cda2bb21c8cb7b061a0e4455d4cc5800e33145ed830d157605c40cf8bcb19960c3455d8cc5124a2f6a662ccc5168d33260d58ef2998b1b5c0038cc9179633145828cbb199711445ea4cc98dae0c3455d8cc50d922c12662c30d15763ebc94a8bd924fe2972186ccc317aa0c345eb873d88ce001a186ccc5160a330c5ea893f127a1fcc5ec830d016e29748a1800709ba1cf2662ccc317aa2c345ed893f127a1ee49778a5d17b2137c8f18cc317aa2c345ed92ef17b21ee452e8bd708c22e94192901b0d0242d2586cb0d14ba0c349458bd8961b001c58694611609330e661920517b1330e6618bd7198a2f6c664872125d62c12661cccb17b233346618a5c999b332c5ec8cc517b633248be8b049997332c5ed8007161a48bc5824ccb99762c141a1915f0f82435452e800705e2223a664c007161b332452e8b0d061a2f62586cccd17ae2c346658bd4961b1c745864ccd999229741788129051e52345a34cc9904233245ea4ccb8c2611445e54cc9927e24f423394ff17ad33166608a5d000e45f4582828905e64c8a661c007051e01f45a3430d968e0c340034cbb9976001a660c11f23e62d1a65dd14915760a2465d4cbda5062f6265dd08d17b2469c8be8a5c997343ec17891cc996f4c7c92c40bb80f2144c05d4ca5809e16049a84c8b9b3208c46c74c6d893a127c2ca4c599baa356c0a28e0c98af2fbc7cf40b594d63eb405a8e1c989f3e8c70982371ecd20164028290987b18fc13f4a6b94d63e0c1218e0a986b182c13e4c13982630ce6198231047a3ac2619ce9b04563a62609ce9f18233adc1148ec891cb530c60888e51f593046995822b1e4d2fe61ce839f086e01e2476c8ed17f2304411582451e31304679282391e1d2fe64769343049651ea5f5cbeb17f238341228e2297f3093c1218f9c97d73e6471082471fad2f9e04b908517732cb43774b8da9922a2c54d834715a112ee28384ba96a3072c30546538c16194a599d08f05a12c96847876c8c17185c03c860a95eb4cec57a8e31045a3e0257ac24304563822535c22d045638ca4dfc9bf19be30f411b8cb8937f26fc6618243186926fe116822b1889138e26f85ab21b2138c57a43fb818e0fea47fc8ff14d62c9412689be964b379411a8df895c72cb42804ad7858a517c0c2801528c91bfe347948082cf10dc21c85f90166059c37f4ac38db21c54377431f863e4e2c0ae4a6b91fe3c947b582331c2d204e89e881301f20522532c62d0c6a3b42522c4a516a127ce09d8359251d25a62489210906744ac41994408e8703e43a1496389be0c748e7495992b203840748d6692b335cc06f8e4092a308144a84935926a1d424a8d087040e0fe24a6c233046e3252496c5352879216601294f2902b13441e247b589a212d23d9c04f03820fa401387928f53482c99984b9097e29da3b7c4fb27851b866d68d93065a368a36fc6df0dc244648b4448d8dae0cf41b890ed091a1f1233ac63b0c6a3532297c2d30785142e1218caa8983091c68f436b839611cc23885d50ae61542193c57d0aaa1aac85042d18b061db2159d55b0b450a96152894d064d0a9666084c1196e24b462c8327054a322c23783c719920b4415982bf1976216466842d192a233042608cb7197a0dac193846f078e33241688c59094e1264668850b08f21584522867502c50b4662c82a51916130465b84f708de129c24c8313197a0b4415c8cd10a1614bc66484790ac219d40b186ed0e5e29bc14680068ceb0c9c1528c8b038e251c10681f7189e332c65286ab27d2205433a452f864e33042608cb708de0f1c496450b997a0c9c27b846f0a1633241e386f08a1733442608cb7054a322c0e38327028a304c4a38c4f08de) (q (ReplayFast.packedGroup 6 0xd3e1858aa515a22b3c54d899b067a4874435883a86170c2c6f18a3702de4bac186834f051224fa1a7cb0701f62c7a186cb7d01f62e62185c8a3114a53fa10bccc3122a2a920a3c30d01760de418582971de606d45c9873729920d3c2df82170c3e19b42f8814716ca2d245708b3d22be1f7425d848916b5051e4b29019236e1dcc3ee8b0715fa26bc51584bb099201bc08f8b15028e134465b8cd08be3440c34585f111ce205a2f8c965236e5064515430b8e6e22944518a9b15a2205c185834f068e2a2a1bcced7061a0de46f1816f1de606d47ba8c0906921b5c3698f6a86f30c3454d8ad1159e3bcc0da8a1b260e2a2c1a38378861b02ec3888ed701760c3454c8a5f1bc61c8c55485f1163d2aa607d8f2495330c3450d8acf0e46333c5454a37940e280607d89ea81772f7c51b8ecb240a02ea48ac361253e3f9205dcbdf146e3b2c05d891514022a645548aab1816282c5b3828917ad2aae5558abd138a0a2c5eb4aab823e0a3c0f3845f1699079e0b781e695532a6450b8a3d14f61c3453f4a9981f622e43468a99023e0bdca484a99942e29843868a349403292c500811f143e2e0422f89d4943f03eca574915922a287c5c18ad5143a2a7493c8ad2943f287c4cf845f1581287e6618a1f05ee0c047ec4a1f9422287c19e9309219e3c1a54bcac1168e2b2a517ca97153124565098aa713220a345538aa91f5a147c550859f00de3fcc478c2131b7122ae555836115062a4c7f240bb97be28dc76588ab145e047c48a8ef3017635b435989c502de44c41458a0a8d6747bc88b89ba81773bcc05d86b316ce46341788d668d6747bc88b8b4a81773bcc08f86d90dde2bb42b7866d1a5a34c41478fad245e1acc5728fe52262098c0b4816f204e424405d88f122c51ace8f7911709961acc56d491597be28dc5178ecb11563bcc500891513aa445c4e549158db21bbc576856f0cda48bc5758915051a3eb248ac917122a1b7c1318261204e39b425791630172341c5c54aeba22e2ca49598aea940328045bf4a2f9d9622ac7798a17149648bc517828f14c203ec53d4a2f9f3628bc51e816f127d3e6e88b8a350f062892525ca4301f6292a50bc98901f625fa455caed0cda285c7e8922f1fe222ac54e83c31f362b4a7f8c99f131e26347cdc2f706721a3c6b048ab9de63f4436c86ef15da15bc3368d2d1a6249cc813870f0d160cdc78387c30fd2134c56088ab115a3e6c8b14fd1954e2a8c22f89909e33264c4cf859f1339285e36c86ef15da15bc6968d31142e3c644ba85f71f3702a4848817d1c653c669c3931b29c23c62761c7c128a9378e5a480fb16c5297e7618a5e946f3b5c51b4d05846638ca55eca0f01f627c251bd41f17be378c51b8abd180e2d8456691b707852af66f18abd12ca341447388e30d0534168db8b0708be26ba4b2c96512ce1a0a55ecd051579378e7798de31eea30245b191b706923daa7bad11717c22d24a5a8a5e9bc7286c5678ccf260e2a2a667c2f506263f625efd3d517be0c3466784df1bc653d47f2912506c1333e7798f75199e445c5be8be116923e6c5eb4ccf9732333c6024f9b96fa2f7414789ea9eeb2a9454d8acd15a22b3c8ba899a9bc72af45668d0588be266a5efd3d51a0a0c3436c8d2d1a621bbc376866d0ade17dc93990910e1e338c19b8de31de605f47198f7517be02a45034f75a22e2df45a48bdd160e0a2c3c14de3954a2b345678a8b051622d46f184bd158d3dae7f2834d163d3c967928b069e4f27ac2298bcc974f27ac2328ba69e4b0d141bcc2f506f13c667f68f0f942e28641d18a149e0f0dc41b9828f133e0bdc4ba4f01867a263a778c34328512e0e7838f01231e2e7a5a7cef117060cec5a74f07954e2b5419e8a9c9e030d0c1a48b309dff27bc1d189e29de30d0c1a48b289daf06e47794ecb837a3bca761c0fb14ed3a6641783c29d131bc459688ec8ab7156c7764e739c423cac1198f709ce3174c9504e479e6e38bc1198f7e9c8742442fb43799c860d3e1a7837b06f1390e76e8fd907023f4a1a5c34b0da5388e20090c2869f0d3c7f24e1b870a0e0c7794e0b96ca2f54080c12305ee04041b84e098d1e0bcc35b4e058b9a013c6fec58303ba54e43004df98d563e926eac00b1ba937c6144828b141937b634782f320b9379630581e504fd30d60f28c349bc70bcc8e888e09bab10140894dc38b764b3c87b48298612108a359c68f05e620a43594d6d866e413ca2e4d67a45e0f0a6b0c37120b6134a301c5830c050eb62ab83ac8c2718c4814460d84da4d122aec02b0ab90076009801c8c134a04304860d0c2601e486c45898cfe16225abc03116ad1a0e18d8682933312b44cc413f899604fa6a8c091215535362ac914689270d242494d3b83d20b8a676c4311261336e06c8d6c99a70d7c36f4cd181f247da667cc0916c62b3c503870d851e2f5a36fc6df0e19079e19d9130827b04f40f382e8999b18945344cc5842e182c13a92cc99870d844918fe499730d0465c4cc18f8e513265ec7271fe132ee34d83050d952f6e21c807885cf0c141734bd984da3f8a5ebc34323952f561a0833d15c101de2d3934f00ed20364d683c285cf0d6417382eb055607b44064bcb867a515254bca9507462a5a0d9c2f1036510ae2158427076648ea5d2d13b0d952e1606983ba96f7095c7c14b478746) (ReplayFast.packedGroup 6 0x2ec1b884cd06191d9e1028f3a899b34c46968767099a00dc05887dd1fe60264049817523523e0c43586430c3e24b490a905290d739b47fd86310862173449881fd1eb51f76326856716111d9e2668767041a3fcc0fb8f5b041215cc0e38fad006e34b46988d550162024c5848e6d0c524fa43cb87a30cb203842e78291096625a42a08cc48ecf133401b8711a3522392369cced1cd9133638886d31a5a34c46aa8d390ece0fd40218571099a48cc1e891c88ecf0a5430f47118da634b46988ca7212205f477946d3892a15cc02081c71a5a34c46aa80b116121b4c32c85cf0c2225a2369c041235202c404981f91879194601585570f124d3c9fd4495a10a2392186c371061a19441028f3b1ff200dc8d484948cb73fe47d682411e75187e30f858588ba2332186c371061a19446dc8ff90b0a0f741038ff30aa601048d480b11f06024c73681f31eb618dc7604585808202c40498e6d009a037c2c2465186e2180e5f388c28b0b422c2c28fed00564f3c2ae43ff87fe27b2241d4bb00450fdea0595390c050c367fc83711e760fdc186441784d23d6a1fbcff91e7608d47c18db907ee0f7411a8f8304b23fec01482571cda013406f80730e9e1e5c9fb82531eb50fde12c83f71fda010c8d443f78b0a3fec7fc862d082615745d487d50ca21d5c8d483f7007e3a5220ac62b27f10fde0ff82111eb63f6402790ac86e3120c20a8fed06e20fdc909895487ef10547f6848307ee484c41643f7882a3fb41b88483275638cc2b883dd1e7636e411986eb1f063fec2ea82572106329c73686291fe615642be8ba1269e168a1b8c4151fda38cc7fc83712776105c7f9863707ee08147d6865b01ce27b21fbcff907ee38ca1b8cff91c660dc41238fac86e3120c20a8fed1c660fdc41684cf1b7200940f98203289604641b88f5b1fb20ae474a8767193e3f3a1b8c4770b3a04647ec83711d29105671984150e221f747d682471ff23eb471980e7157608349dc8ff30cb21b4c138808d1cd91f76388820508291c469d58e3307ee3fe479d840b04663e0c2ea8257194e39b47f980db0da510561d084831c6610547d693ab048e3fe455d93b90baa15cc0e383f50b5a18fc5fc8968882b120c20a83a10d7b081c1fa44159b7238cc24183dd1e76159420580e5082a41d2359c25d1cd9120e35987110d7a1acc3ee820d1fe621ac2418e3291570274a6648a3811a4fa402889208907120c1f189d890d73eb40738e32902f0ae47e747f587c60eaa3eec6b327551af635986bd1b711dce1348e6c8d7b3eb471980e30d7a1c467f6908b2755187e30f845b12d91af61f28afe8d671acc3b98c7b1fda1acc71987110ee619347f9840b0da6036c7368257040a1af47c147738d6638cc7fc820507ed1b4e1f186d28e47099473647118d6638cc05d8483119a187a359c2950d651b4e20a855720e91ace71986b308161b4c7f98db9017603941f4871108b62782388c3e901ca00945d480ab0c621d747fd87cf18de3fb42b892728817023c046840a8da7159c8418f830466081c79d46bd84663cea359cdb91c6602ec7fc80e5082e187e4f6846113b117c62b8925a8b0b0fa41f28ff30ad63fb2241c417082a3fe463d8fec88172dec73643f7849a3cea1b8c14502050d3e16a93f2861b09047d642e584b2125210bc205040e085a0cdc6d31429014e2c2805303b904fe01b8188817702ec0cd80bb027e0c341ac82e50d920d3c14a8fad060212ca1a7cb7d13a2111c5c3430d861a02ec09f8371069e0fdc4e089af141249b44c243f7852a3eb4144834f852a3eb41728b9b165e2bc44e8834707ee3f941a78e6c87ef037477981ad1736242c4878b2f15e2291c8de8837227a0f342054371999202ea1a7c19d1de50c3605d91c3027d085e73e8ff2827f02ec09f819b835e3bca09fc30d0176085c1bc813f172e2d84603833d1fca0d645b08c070dae2e5c1e1834f21d504fe0cd86c9027d066e1b88ba6827f0de410b87230e223f94069914b027e3bcc0cd83f71a5a40dc26d826323ae3eb435e828f13810dc622b88ba827f0de410b87230e22034c8a583f702e234ac697861f09061acc2f8837122f60f243e0813f16411cde22b89ea8e472df422f89d08d7b1a2c35e86d7252a1be44d78cc110751af67f28b2114120bc41478fd91f5a1af4131867d08751c465ea8b6506722c8230fcb63163e49b460445f18be2120c30f86b39c162b8230fc3710f8644f43e087ad264235843368d2d22f62c84091814905ae1bcc07c829b0fea4edc16545f1947229dc53c848322f5102e3418b9886f305c40cf434f85e60bc4602927f14e90c361868bdd140a111c5f8430d8d723c9a10bc1ad1de5051e37b8c04817702ec0a38217069e0c3c7798217069e0c341bc85f127aa187c50b86b3138a283c8c6840b28320bbc14d868b195a128481946d3949a295a2f8c30f0a3e4f54525811f143e2e044ea845916e90de628f93d506f20c3c9ea85f10c3f0a541448fac8be325d44cf898f240226821bcca1313222a8c550806f1b7202a490f8e32869f0c34661891511550c36186821682030cfc080430da0b20c2e30a82950d32416403c94fe842f3b2c18584df237e1b3410b430b9d960c2c10b8133069e53d46f18a37061a0de45eb840b20320a6c3e0837105de32b434580e105450de65f080fb1811)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285e50b89749517154c2594a7388b6272a0f7c1ef14e529e61ff8a0494ef39541198e4c947328e46af43ad80560eb2539c361050129ae223845d170d297e0b98500949b3de474284791f0128e66c982331b0528de7bd82331e6505de51b80e7147104d609a8176949705c41b04a47873a0e7c5ed4a37946e373251cc0db1cb528de0708e0e9457004c9814a1fa9a2061a11fcc9519ba08fc62147738ee6062a50dcdd71c5211e4718440b881636640728e0e942706b40c5496d894e058a4a6c2a5129a310a33bc677228925968ed902692ab555406a49419e6638ac1198f7a927f3cbc7bb82331c4d24d65e98dde924302b487492868ee706240b881bc8e471c8c3b98d9891e323c46ba49158b9237f2485d08f281523c66ef80d71c89209602b8824919b1bd46fe44d189a2136c84348bba502098c8c948b39b2636cc11d8d5e8b3b096412a859c9157250468148a39ee23f5c11a8f2a9127119445d40638802018a435c1811d79217679b82351efd205e40b8fe707d236ba40bc3e307ca36c2403cd831b6608d46c947ff9eee3cbc11a8fe28feb127c90b47d59cd237341268e4c8f131e247ab47d39c9a08d472a47b588de1ed23c4cf0b046a3d323bcc17d20a21d4a3b9c0df1cb51d9e0ac81510969102e074840a882f071c20b475d837a156a0aac15503791d6e8fe90568eaf47f40d44753a6d602aa391c0e901c235aa387d38703021de2328c82305d1184e98a91f48c07035418690968b3b2cb4387456b94e6244a24ac4a50155120e2ce882c8817039c6af430d80ba0352172c19d03790ace6948d1908f231720f6c1ed0905085e74f82411dd903f61f3865081770f741f2856b1fd102ae0be850080a7051407e402580a60acc172830d040e3fcc1028db90176103410b8e330816009412f8f5b009e03941f480ab2a0201ca10bc2051b72103421082071fda3fcc0f98203042e155c01588b31eb63f643e587d30faa013c2c087fe861b3cec17282b300a602ec1868db90c063e0c682825f1eb63cec1328e6d04263fcc2c0861316b241ba186cf3b0566014c17280bb061a3d6c3018f831a0a013c014840d08423fb42b283e507561f543ab807301be1c8a172c05305663fe424a82e51fe51b4e1268e3285cb0b9479d86d3040a36e2369c2e51e76097c7ad86d304063f62369c04f0b022e541f48801100e1e5c3aa9405215a0b4c74a82b71f9d1256159849500a5180e0298259056512567fc820705ca3cea186c2b304be014a159c053017610347fd8495061a08146dc86031fe61b4c7ad82b31c66102c012940b0f2a1d6c07280aa856715f46dc840d08423fb473e86310aae0acc45946d380a607cc186460380a6081c186c4951ff6014c05d8f3b0c063fcc1868f5b0da639b412b8f83046638cc21086131fda1f4c31883e3100e254a369cf3b0c063fcc1868f5b0ab212547fd80bb27ee1e543e686131c6600b48c246138ab210342108fed006a1fd2186cffb0c063fcc79d8559092a014c05d840d061a3e0c1198e3308423fb401a83e307561f2c3f286128c073cec24a8ffb00a602ec20681ff1eb6180c7c182331c6610847f688f10d67159401a804f07ca2d7c9f746038176014c79d81ff1eb63fec20682571cda180c719840b005a1acc06b88f08c07421424acffb00a63fe424a86031f0608d43b3465b8cb64fba301cff904a63d6c2e4862d0c0512567fd8ff900a636e424a82071fe6154c31582071fe607cc7ad84b387d2429a24acdb91e7612542598f5a8c07095c36944b39ff63fe411a8f830052157c25991851cd912ce12b8052892b3fe479d82351f060c361298053817610347d680530c061d4c24a830d1fe618f40fb82091eb61d747f684211c6629ac07382711cda4fa43cb87a3052209bc259475d8b0218f42ab83e30b46200440187970f9a07743acc00107550c361868495892a180a3a9c60300a63eb405d840d1ff62fe431a8495038e00ec1068ff303ee3d6c3a98f83157617342108ced1fda39b42ab83e300aa024c9fd80230212200c9768e948ea707dc7ad820d1fe6421471980e7115639b421888a2892b12549d546b3a7ee526405546039ff23eb430186b2882f15dc305430d841a014e7d680bb081a36e420b830d01d21dcc7198a6b00a63fcc1f486fd1cda09a442c8f5a8dfb009404689351741014e6dc80bb1f5a105c18687731c66009453580e9081a34ac697859703f23d6c02787891ff618fc1388e6d011a02ac3ae87590e821d4c3af805303b2224c03880bf0dfa112c22487dd94164814502478981761dcc719802501d2103431a940b0f2a1e5c3ad87a301560a440468e6d04da082c259477381d210342108fed00560f943b98ff30c7a22cc2ab885d194a1f4c7ad880703ea169c7ec881f028a0b0c74a47738056082c0fc8fd91eb6013c039874f0ea21e5c3e683ab0a4e1584a028ffd05a6205a186cfad1ff20c34359c2471c650c367fc84171f5a230c04b90611b7203a431d80bb081a3fec2e486b31fe6154c1f484151002201c3cb87db281611a418646b381d2082c0fc8f5b28160fdc3cb84310f4639b4148826d0965196e3ca87eb0bcd105e6dc80bb0cb64eac7d68f3b005210342108fed01d215941f283ab11ca1f543ab878900e639b402784168c27184c35944cda2b220b21b8c43107ed0c363b98f5a8177) (ReplayFast.packedGroup 6 0x11c623885428a930bfc158447180f20e7c1ce932d0a2611c49608d572941150e00c8021003e0044a0189110a7700442a4801f0a7602c42a185f70a9f1cbc14b80b48a870a4c4814393831a34dc2a6854310d221c4003884d0d1a23ec90e883710721fa489483930da22144a55883f202e5204430854f035e40c4429859f10c91b460b88011003e06b40588186872715344348871109a063447d921d106e1fa425e8b2b0da201e41cd931310ca359442991c1295620fc17b9505072523ee19e834707270e4c42848e7924638fa2a1cb2b1a6e15340088021003e0064a018543016217149b281ad11ce1cec37289030c922fe2473c01f002202c400c80212806152429d88e70bee34bc05a48e7a6ca06ac0d685c50032008400f801128061dcc47d86f28b8b05c40d781868a872cac2a194010dca237a2a1c53b0a860e6c03c93130a9a34dc6b285c5073a244c473896112ce4e241468d290e76243c7e0833d25fe098c8034d2982e234a403c491380f205c4694839b00f24c4c2a68d370e76355448983350049359698680789aab0e6c03c93131aa9153e03c8011073e00842a780c72069358637489029aab119c4774d3780f218945fc454d997a1532695c3e31b79344e68984791aee3b82689cd7b1dc915362448d130a9a01e42a4839d0a7634ac2fb8d55258a291c90285f904ca244c6b08861104e34da6b0cd130ad648144898d6111ce0cd47d688a90e2a259a6b0cd130ad64814489846711de0cd47d688a90e2a25ba6abc6e5015535562a4853b1a5624442fb4d378ad6001c41f8871109a140c25f833d1a670cd48154d2b9a5650046aa491390a2244c233890e9a631b240de4d2f8c862fe2694c1ad2145344e03c839f073a1cac1498317265a0e322a6c0790a26344c2a680211a5134ae5238bf904e20994481491187360e7c212456b8ad60a341458850918724444618f6f04723f1a694c2b1063a043c34082c89a0f185c5fc48cf88064244211487f867221fa3b8cd3703151d2e01f81a6824303e4467812110121d2c23e4359860204ec1ac928f03c2074c217cc6f0435059e36b869302cd065e86b812902de065c217874882cf04a40b7877102cd341631191f499770b341068cba8b730c6c2dc92cc8b130e6c39593ad0b112aae1a48aab2439336e92090f6999f18f46674919848a08bc7bd8f810d563dc2488c8c3045609147c945b78b6e24447a482391e392446118824b1f25240648c89010bfe244262ac453089a2dca624cc5501b631225f6cbed1f9218f48074cd199a23ef43168fbe99a318dc3188fc2999f18d431d900c999303840738dca998b08e47254cc3998637141278e4e9987092c1248dce97a708ac6e984791c012efe12182371d0611e47b343859d6a39dc0a28d7083770e141c381bb135326a411e919893533a6c1228ea2926b093c7e34217846e3d920ddc21703751cde5e98dd91269187e4d48a7a8b0b161430f89df0e6e281253fd145254d28f653f91b71479224e4cf898d13421ff44c745858b0a224a5b2d14d16c9224e4498bbf08b22f725b2c1ed2ab1045e08b90f281c7397c5b280dd01c63742660c6371f4932de6a98d4308f2319a51fc07f147d32b616680f3058d0b6634787f125e60b6263dc5050a0603ba500ca011335045e088811718f5327e08c818a98f7057c82549a98dee29824b1c98d01f626a2467c4c5023e233c9b046959a661a044b18695254e4654106927a98bb034462e4c6f807600e41664c5d87ae0cca539c46714e530f62288b8897c307348d743fb86a60fea5efc8e517ce4eaa5d2c68106361b6c36e92a70b6607545d24adb9c7638943558e3e903f207c7ec41bb9c3606ea16cc7f10fd20bd416c91b495072b6c5414bdb8676203a259c6310965259638b89648dfb035c37e41b1868206c2342c2f50d09297e23a8a5e882b154c20a45f1a7ce0b72215c4210be110a6214842a89c71c9c2714a458a2e2912063c0d300f2031a272c34309c90a66262829897ab11544e44ba98d9227325d3cb9b07850cbe1a1832e974344f43d7912905ae2b769bb8add07992e6e8ff91bc95a304ec5684b998c16195255ec13b0d162af25cac45116f11cd639a8fb2830704540c14b9385122812273c2f7158113961b9832f8f820cbc83690ff09ce139493e4b8b88f23b320c1c0af03050d761ae91ec97030a243c14b7b88c611745b548dd86ba23722cec0970b390db619d836c80a7009c0294b6599b635924a9d3d912a52d7e14591a6924739d406c8fca8d2f248c34b48a9867a22a25acc13b15792d1e3128612965f493c8fc4b2980b640ea590d46f27ea1942198c6d706612c7ea1a828083430a2c0d04a2d82e22c7c00c8a2c963f05c45168a2b0012005c02a875a961351844d24b0788be11945b54affa292269257bced50d563b3a578ca4905ea0f0a575c1451ae52b9629b936893fb27f44ea4aab8dae410a34bc69728562bda549c9d715072aac4c846978d2e2a0a263c4c723810fee9aa83fa95072a4c54146858d1e1a122ccc33f0b312b6e1a18f0083430a244f640cf827651bc06781a095a343fc1ac86f90d164912080c2f7231a0402565d25307852b0619e9038957b0d649224aa5867a2a9255dc11f03cd2aae1a489b6955345245804aa5a2e64c22551d30922ca134a54dc0e101ce355a54cc0e51b91)) (q (ReplayFast.packedGroup 6 0x52ac19a88eb16ce2a7405b89c3276611444908c5d16a90f2608791b9063a1a520b3c4970792059a283c957202d11f6394922a829719fc9e393ad106504e60a3814b02710e9e0e681c7021e0c74162414b941a270c941899d236e42341e1413992a6051c5068a0b14ea47a44e98a0d13864c2441b87e90d1a261ca4084d30aaa274c50689c3261220e486b8987223e26741ce80f905ee132c41b87af227a20d42d4833d2462001c43189ed0a0e04e423e83a722920f0c3428123194a052a431c9d3141a4c2441c90d7130e447c4ce839d02124d9401f8863015a281253ac147035e06dc4ce8987296a270a4afc22b1ae1254ea7281468323186c9ab414792be254c0c8814717ba0d8c37b86831809051e0c88bdd12a60d8c39581468323254c0c8895f036a455ca62807b124106464a9895f03220fee0b881ad03060fea0c8cb6114ea254c566811f03221cac38d8c0523e6301a0c8c953062629d4566811f16c205bc5c98953071a0cdc0c887810fd244f43d78bd3069a0f0a5e9cb9312a60e3419b8a75116a2fec25f895f0d0630141e681490d0a0bd4347806701f2075c16b821d0536165c8d282c8972f2cd413e4b938526254a502c0c70eb5254e5cb895316c22e4c5668bd314ea5184502801f180d2f4e5cb8b6117262b3408f8bb914092e4e4a98b9716c20cd401286a316b1254e5b083c3172e0cd45c98a7505e20ce45e98acd140a0a2491c94490f8243fc8de8c0706be3f4c7d08211041e07ec1018fe11b5a3d54797895303812e4e5e98acd172e47b48a58ba704c22e4c7d64bd3878604a45cb8a0516c22ee614481e7866a079a5d3d4ab174d24860578920974f2e9c5538021836a00825d3cba5246a26745d291ab15922a744108acd202e1fdc3e3880f0672256a1bbc28906ed2e965d294ab15a904160868105018d2e961b186f5174a482439d94ab159a043c4fd8ac90a0612e48848ba715392e965d287f70f8e1bd40d5899d06c62ee45c1880e979b16cc5dfc9110d952ee60d58a9c974b1bd41b181b703562b3439d901713f62b225b2c33517ad2cae52a8bc716e62f148d38ab296432a8419a8a94963f0a9458f822b0452325258fccdd0462323a586ce89012e23b2526c39d0d2d04767ef8a4d045e04747f4454982e61522031c06313ff189c4ff8b1e80c7018c4b7827a95bb05f48584aab807e05fc8589232953f37741228de0945328a4121822b1ab129e6a668bb8948f385411b8f689453356c11b8d8e94372ff42338c0093e730045b38c0b281a2b4a4f5cfd70d563fba4f3c2391ec9221644289e71f79221611582451f1511e657a88851fbe286c1168e8508f23de2442cbbf17a6221200cc01913d608e43d88df91f3127ae7b68f610d563da24f3c2391ed126c637b8c00935305bc555499993523bb474f82411d910d662ed8550802300441ac41178022045a4b9c01116c925be00892e892d30044a9743fb80220fea173c01105cd259e0088ba492cb004459040cf8022033a4b0c01112c92486008892083db00440f64651802219423adc0110eb51d5e0088756924700446694829802220a248dc0111b85245e0088b0c8613004418444e38022138a489c01112d12446008913a863f004418f490f802227ca483c011251d1b7e00886de91f70044882468380221a0a248c011092123de00891fc91e7004451448ef80222662471c011153d1fce00887f291a3004499c41258022049236ac0110da922be00894fa890f004424348ad802254c2452c01129fd186e008861a9143004486048238022208a2ebc0110bad16ce00885b29133004492447bd80221ef22ddc0110b7518660088618912f004494348918022472243dc01121d1042e008810a90f300448b1481d802220720f8c01103e121c6008907890d300448254865802240922a8c0110aa1008e008802290c3017c10e4853845651da00ccfbd00323e72428c22b1afd213611c8f6690932b1c07d8bfc8ce719cc44189d09087137c365483f894a12ac858474b99ca475462d470d802247f480a46d39e36092470346b98d723cec6fa824f1e911ae635c86d31ff11ae612582491c790ffe35c83ff0e1a111c2288bdc8e1b29e435cc6b90e1a113c22989ea8e1b1ae44f3846717990ffe5f883ff08ba2f3a368cf691c06090c7bd456b927214822a6c1cb038e4cfa29dc84b11c6119c4754471835e17143a5839d835e4d4a1cdc01103964c021c9c2491e2d0e4609182f515b901e639790ee8043004487a810f062a05d40b9831e802300441cd8689117d00663558fc4802301e46838019002211c469b854d004225cc48d88f710e225bc147807d24122242010c019002211c42a68021122e23443469419241221ea010c0190022153401088f3109a23bc14791a7241221e2010c019002200842a6886925f220e486b911f241220fa010c019003f40643e08bda803311c41c98d370a9a22b444c8897115e4c2419e883b0f8e210c4078896802311c41c98d370a9a004445688991142225c45789b1114900462388d370022008400f8019073a259c48d88f7072221c40b7833b0a0621221cec471073a241c468940d121d0e762388d3706860e721cfc3350e190e762a68079073e0e745238bf9265a185c132873b0ad63ed2238c0110042007c00c94030a7611c4a0045438b6e0e2647683891d79) (q (ReplayFast.packedGroup 6 0xd2c1f0872d27aa48fc26b86cd144e111c512434b8e5a0d2c25b9032869732f409483e10696404c3f4872d0a3e316c9ea86f5247e146462e819b0796125c07d82f31062382452d82870b2e4bea24bd3d514790d2e24b84eb09d20d2a1f0c72d0a3e316c91f851907c2264c4ec80fb197a278a1f0c72d07c2132645a800687c332f43968c8b0a3e48fc64883e107463bfca5a89ba87c31cb46458cbd08da147c91f847729c232441f08c5b0a323fb426482f712c60c047ed44c993660c04a7c8fda87c3047c26482f12026125c89e83e102993246396851f247e11dca708cbd1916316c37a83630a3226544cf83a305ee3f6c180896306820d8480044978a1a1a4c24b90129917316c9ea923f0a32481c50b4a11866a284262ec2892321162e2c590ae8eb7185c98b40cd819a1d6a62dc39d0b8a00fc0d7923f21ca128492a9056989b00743284c3d99163602007c00b001d30d61528c35045608e46754c3599ba08bc68f400f801e003466d4429839614fc2a385d5085130ae020803b0815305e2a08535052a30d25b4cb691b3529a62008a6882170ec4085936e982b4ffc4004c07851232e249ec93d16dd3016032802297f70744839853719212fe621390730ccd2fc606f87b297d336ac11c8d909147228c5f48f1104963dca5f4c23104723cb25eec241191e2f5e64e824519290906120823d049633aa120cd1f048233724a2c945054a347c11a8c9497ab41cc0554bd3965a2c8a5e6ccc91c1a036c72c4a6f81f622e2524c9a10e9a283a522ca45149229bc6b44a4581be291209fd225027e02225d2c1150212008a594cb290c2e1cb498b4b93974a2f345c98d80979b09041228d82974b367c6c4823d1b652e4e1258d98970f1cb497d4b81847a3d025b4c23d1b092d86084811507352cbe2d792509653095c30b809d299a1cb432b456d8ae615b2566c5cd0122089254dc09300be008a54cc02b0a3529f602787938f26502a46dc5af11b529ee60b8c150a0129d66738ce90a0125b624c896c94df03a454d43598b0e0d62421c69b1085249e028892694d329a402a8b2894d32cbc0444a619d660b4c75a4a5581de001c22e844717d1292607080db1ab529160748a988217488c085458d8b0e163413e4a3b985611745ea49e7943a279c3394a1d943a274422f8146943b117422d89d293cf279c4f6955514e62dfa4f6c957187a274a4f3c14716fa55544ab4987930e119c2318ab2930f264c230899c92af255c5c3845313a1255e233844f1399069612b82550349250e144828b1339248e1af883491d71b641af911d1246446c2fa8a448d9b1c9c3664849909203ba41ac1710a2e41cc28084a7094a183482641678d2604a441a8167106d222e07b80229113154c4a14887910e22247d8822b1f09222612289e6910f3f8c7bb822f1f411b1e18d85b30d8d21be626824319e5218e24c8473179920ce6678cd08e8b14fc20188988adb15b432a47078b2a154237bc4910de1187e2d794ea8a733e84713822d1eed146e2ab83e30afa55721fdc573038e05f484893b7112242c21e4c55707ce3292139cf891c7208cc7a1422384e628741118a7d124a051c1118a7d04e628740b8819f130e1144534435784e628741118a7d06ae292419a8a3a84e7088c53e88890db209cc524928b14f60f2429a85390d0e25a45768a61028e1414261851b0dee261a1e4c9871112088c53e83c907f6051c4578aec87f70f241118a7d08a233321e4c22314fa09cc52486d907f61c640a389870792547c53786f7202d0f261fd822314fa1c640a389870c3e17dc2288a692aaa0f2237bc7f714761f1c5ed461f828e261c2f6845d14c10fee1118a7d04e64a2c53d8a490db2338c1e18a3b066a2e044c342738446507c53e4223947601a450e91b720320f0c3f686f70e0e405c846814680d301a451d406d822a02bc3b9406980d24e140a3914907861bd40a38139035e0fec524833d237a20ec3e3944905e6439c53d40698dea0fec52488891116221c30f8147027206bc1ce85c523d6186c01f80ad14aa28b419a82890eb609b41308f631b32088c034806d018e09cc13c80eb01e63d2c3a28fa88c3f14641fd86f50c3e0c0c537461f930e0fec524833d10de405a1fdc9530c3e20cc43183c314f60fec9778a1c90c720cc8858707143920ce44488328c3f222430f88338e561a0a30fc9530a320d8c30f43fb91120fea383c6f70e0e292466389528e0f261c53d870725f228ea383c34310761f1c4078a3a8def1bd40108a6f0e0e1bdc4c34707a462051a37bc6f50042046483b83c988c62952181c8b509121cea010c02106050dce181872b07910c0e1818b312412051c1818b9f29562a9c4e992d50a0614145c88b7f25ae118c5b9430386e606dc86a8303174a06348be83c306c21c1c8db86f716cd1c1e60586f78632432a1b9c3030e76137c4fd8373028e2e9419a8b6916ba043c340831d25e20f0c33fccbb02350dce181873b174a051c0c68b8313f619fc19783730512001c34ac50325aa270a33fc9fb180612e4281870714190c0e9ea80250792051c33f86950cfe0c0c6058b6717c6141496a94ab15a50c0ea558303066a2a72181cb83016e3bec1b08335060623ac08793b321ea52ec0ae8c9b02ea00dc011469596fe1bdc5ce467f916a52ac33f8b9f17222a9ca068b308cff) (ReplayFast.packedGroup 6 0xa4c14b837f0dd202d21bfc293052e4cfc2b989bf06fe153c2fb8735109208dc1168cdd212205ec7644a118afa160c7d281f91ea521262a78293052e0dfc99f85730bee26fc4248c39212205ec6ee4849852e0a4c99f837f0ae6153c39a85f7137e08ac621909102f6377a39ac54f05260a5c1bf933f0ae617dc4df82a5212205ec6ed8293052e4cfc1bf854f0ae617dc4df82a5212205ec75882431d6d1b463688237045a3e922a7c2970a9d0dfe14982970316212414b829315ea4cfc58b882d08f203bc0c58007015206e450994ef14220dfc1468a190e6a29c435580b50c96214250cc0070372051c56486ed016e1cac50d437f85260a5c99f8b17105a11e40c580ef0372284ca77836314321bb4395837e9433062c00380a91c1e28440dc8a1327962bd499f8735143231641068a470d5629c622e8bfc943329b450c80b714e1289e49f82370ef126c64d88233046e3a024d8ce85049239fa2a4cc4f045a090c7bc42178a92085a4b1cc4f04563802428ce0312c638aa424c3870169207629c85491c211de649f8dff046237aa369c2972755187e61c823d1859182e3058e4681e303d407882c88c171b4c11b82311be5133661e823d09990a5e1898296899b21446c0437b9a260dec73d437f81de212422d89b086f739dc1158e78852f0a5c266857324e601041bf94df24aa2cba14bc37f210a0a5c1bd88e486ff182c266829706fe2f8449686ed112215cc1bf834d14fd182e14984cd052e0e341c5860b06f615cc020927318fd182e14b818127a20b32266d085099a190414982970c160e041bd804118fd182e1498aee899b0a5c26682cd030201e2266c2970dda1b6c02080b100f2006c0c082c925ee0ac214bc56f0dd21b9c14b839529be06d40d6817d193634e48428a270bd2320431f860b0ef2126c2548c8d0082133448983f10112187a305cd3908e6182a3bccc810ade1ba43738297072a34e43bc867b103932063748297210a0e540d6817d1a7215bc37394df144e3204643923300822392643c5e90dd215bc25584a926e6244a640c4a5094611cc9b988fa944f326c9398a27165e4fb492a851300822c7c28042978dd20a5c1be92c0871f34b4152823119410a5e2b7838f052e17da1c7c6e9071e15bc37585e904c253945974c7fa4aa0a0262ec1192a3e1a2488987728a93090c1158dfe87130e24374837b85260dec1c4933f163e32342a482cc98b742442fb86e521610dee149933f07122c7c646837b0a931b94555437b870e0a4c99f8aef015e0bfc1bd872f030a0b2c0b98549039a51942a085470e36018a517ce9f1dde28bc7744c17990631a41258c78862b0c544a04c0f87e6084c1f84c05919207c249ac9351c412fa65f48da4977f303c6408c7f190e2a663188a98969b062ca3682c30de12cbe1ff90550b0917fe229844f0bfe2822590c3d701a210e2551c187153705d4a6649538a32254a54bc0450082062a547c4a7094611d46024a77893a128403247ff9d3a3b8c1258edc8f8b1f143ff47d39cae1f4c1258a76951335fc11c8d8894ef331472b4a3594ee28d2517c0350a3528961188c6892832484512439392820e4c11b8a2e950f3c446fd82491ee1298e7c78ff504623d1a51ec61b073928d66e38dc504623732517c2311bdd289e2e991610cf928964348186942337ec706822b1c41276649c903292c708ac70a49359bf608c46f343938726380a3eaccc30fa9246e00d800d0161218e1c0818a906308c47c347c58f8a08e41188f3c8f8b3c541258f848eb700dc01f815c8e8b3eb449a8e1c832f0d142848693237a065c41c46cd97ce23a22d5c31109c5066e376819b0de50e4609183751bda1f043e187c50f5a1fa489e912905ae1adc2aa83908a6f0d041ba87c10f8a43fc894933521f5138e26f872709c616ac29b854703cd19e602a813e8c131c7436c86090dd918660c294d7030d162636c87150c321bb21dbc3b1225a4c441db86790806154228dc6310a3513ae29b874489d32f844314303a4620c0a26bcbe1177d12de2c493c6892f151460b43c980560f220c8c19127050f860e48a9a86b3072c1ac43a3839a19942a8434b8856484c1e3430f90d21402151c4d5123509ce6b68ef083db07240f6419b8db623ea05cc0b90e5a147c9ea8c5b033628541b18a950dae0cf465e8ab5164216f20cdc72d116a02e439693d5247e316c28f819b29c23c3c5088fec833702e41f0872d0a3e316c9ea923f0a2201bc65e88b529c2066c37786ed051219b41518d431b823eec820921f040a09ca0cdc72d0a3e48fc1f0806f033622d4a7080b9197a316c9ea84ff0db60c3c1a58db91b820cd4517434b945604fc90f94cd002e016c05a88fb0c862cba187c4ff09f6538403793d50de619b41518dc1027e016c02a8439089a116455c42a3952e28bc3468aa283cf23ec44886ee83371cb445a83e1247e1cb462d80b903362a1c65e8a8f05ee01bc28f94e115120e8c7f68dc11fb608241078f43047a3eea0cdc341051248e205cc0b9023e0f84396851f247e1464903828903ce066c5a080fb166d066e037819b08b22d320cdc11f0686522486240b986960f84396851f18b64f5491f819b0172481c22c8a630d1a28d415180b30eb5066e91f851903360c3c51140b9892e48fc39693d507c211645318a5b0d1a02e41518a34892f)))) (q (q (ReplayFast.packedGroup 6 0x2e409c84c112ee4a0c4c482f3158113062609149130913be181800689831b24222c44f130110fe02a8022875b13e4412886886d7278c22489f886b31a045f08682865305bc36b84ef25f10bae03d886882cb1ca434140a585260814194820302ca0ca41ac82070082071c0c0836b014a08e41528253012e095c54740a586520d640c08207014a0bac101846f027a421c69f8d0d1a8a309463283e7028a29421b5c2eb040611bc09e90871a32306c4558d1b07ce29421acc0a514e2289a194c4f9031229c4052c0a50c9a129425184f50c8610dc4a582eb08de04f484381c708e607cc2ca882914a9029624c832906b202940c08520814b1294253820306b207cc15b82e9008a08140e384f706d60a94052826104ca10fc389844486b30eb41ac8203040a3064237813d210e3424175820703e6342c65483e9000e2eec22f8872875b080c102896d05d611bc09e8a51044611940034359840a080c0e384f508ea128c455878f00820d644b7843886b30bac237800703e601041028203027a071c252906b127a0bc419a80ad151e09844b98ade86530ca41018359040e342a1acc2031a06081460c846f027a421c68482eb07ce2dbc19a8b3a865314bc10282eb08de04f4843853306520d640a28c6107ce0eb45b787cb03e60bc43cb8be512750d66101820512da0bac237813d14da29442308222865314bc1948205181a11bc09e90871842165c1758203094a126437486cb184e0d6401984c1180114ce1028533040e308a299c203040a14bc4b6832905d611bc09e9087040e34f4374846f18c6351c0a287d10d3a29b2297c20505d6080c237813d210e129425382c3040e07cc15b82e90a5e14cc3278d3d195e308c6a38cfb00560b4c32e88110d3a2c52327c4a5094e080c17482eb08de04f484383590d5633fc6a08cb307ce0b4c57d45339a12306467b8d0f1a1619742b08819075914be175846f094a126410182c3040e1b2c09e8c01177a13062308bfc86530bac101846f094a129c26083291a220b0c10381f3056e354c6a48cb505d2340435582d31631130610184a50932473a194c203040a25b4175846f027a421c6338c291a860ca41f28a5085d70a4c17543299a22051461442eb8a660ca40f982070982071c27c82eb0a5e19d40c281f30082080c10284c112da193a33ac4990dd240ca327c46f027a421c0e384f508ea128c0de80c708722a3c911906a8a5f11cc25184a50c86165447d42eb8652080c260846f027a421c239847505920ac42978203094a07cc25382eb040a130427a84a304c210e403287bd0a1514ce260878e8a5f193c65b450b827a41aa260c329008a13040c084a5040e07cc2b9813d038e11cc251850b0dd6165447d84a301624954822906a8a1708140e380ad151e0994206820508de04f48438bbe89830ca40f98045040a071c1b580a504ca071c1948205008a07cc1b580a504c2129419481f3094e071c022836b054a080c15b82e909ee1c4c21f8293088b13e423a84a7120e1a5a21fc4a3094a129c24c8d15046e311a052c4f909ea02921b5c1f3040e128c252836b04b21652052c0a5151d0ca619482b9148d0ca653883290f1d0d6660c86ab184d0ca6538843f054a081c101846f027a421c102896d088a34fc6868c6519fa351461283e7028a0d641948a32888b08e41ac443f8082071c129809704ae08145474359840e080c237813d210e12942538d031a3233e468d820503e614cc60d88ab05d232ac1f382d3144504f609e8445126a11bc9e082bf0af211cc161850b0572170410384c106b22894297843f19d514be122852e888b04f449a804908de20b40e382c3088904f609e820b126a012409e846f105a071c15e84448a17128c2378499126a254426085b506d504f649a846f027a11cc41681c709ee16d44b444c188de0a9461a83c7142504f609e82b7126a0124237882d038e111623a8499003a28fc011413d888a0a1c49a8049038e11d425284990a1630d4260852f048a340c67c8c43012e008c31d813d147e17040fc83c305a632aa285c935094a1114143804908de20b40e384750946129c24c83c714260a941b585b507f228fc0fb802307360ba481e850b119641f433a82d319f2090c61f48cb9a06090c620450b8a1630c233ac3c305160a344d589a529ca113c901452f926a0a1c0248579038e11cc23a84a50932343467e8c350982312c04b8023027a28fc2e081f906b232c433a852e888b24d423784a30932254449a844507ba11bc6788cd919ae33ac32e83c714260a941b5857b0b6a339c35585550b4a4274338444589ee111221fc9350bc601242bc81c708e611d42528499186a130461c8097004604f451f85c103f20d64465843f19dd29c61618a4789ee1bc2260ca4709823372523c243049e33aa513c4f9030928964b68d1f19ba22ac692862f044528661528a139426310c1158c38942708dc1168cdc926b128c24c83f3041a0fc2424ca2518f1207e49a8237150d1de61188c2c8e6b289c78a82490ef10dfe14993aa852f0a4c1bf85d503960a5c2b993d12772244c2a085af16a21962369cadb103e090c62b4297852e4eac189837f0baa1b4c2fb8297143e30bc2a7817b036a1b9439a82268c3f187c11f47358016028c83385010946159ca3e926e8da71cbc369454fa9de062427c904086ff) (ReplayFast.packedGroup 6 0x91c1218ff884830a1c12088ed192e183c474457f8afe282a307c09720e6182659680aa8aff06e40d68147016e267229ac8f7120d09061208bd68a13027404988fe89df15bc37486df10f242fa264c27f211209ea124c4a70491131e14a86528987015402c827b20c20a0a243c301056111f639a893e88db0154434445584623452125c28d051601b20dbc1c7039623b208bc361149a1f12088cee71dee092c75040cd98aa2e242328b6c80db03340038489019a001c42789d500da06dc8798111022e05d40b98486868f1bc437688fb0e750336066810d13a212e42818619136d057e0db89d4821b0d1c22a851902be043222ad23f021a0d1e86a847d08d9065e4b794bf00450336036871f0c1201b60cb800700da03320cbc10d0f9627444ea89d7032e272c2618505134a1ff44db4197821a275422a83470a2e05c446385f30ede11bc0b88517109e065c44c4347821a1f2c27d8c5c832f150442785f30b5e0a545cc416788de10049e2860f113103364ea80cd24a611520afc9d1252627f208bc7c90222352c08b8770821b275408681b700da13ba086c9d502be04340b3857e82bf274c4eb8079043e47ac4e4859f032e26444db8ca315fd04364e989d5109e06dc1a3920913a20434087815f08c22722086c921128204340c5434793960d1c50e44c393aa131c26189cb036e412451d44c793aa11543e58ba91396110c4e8446d8c12001a1a3c519229227f4873847d21aa01b4003421f93a6087c4eb8347134a01e417a81230db2274462e800708c227242368773202e1dec3f880670fd246d481084bf8b2e19b4a3486f088db274436c8c5d000e01e417a8123099603e49854347843e275c1a388c90db2213c236868711a111b636c884f12d214d4468434793a229cc4e9421f8d52274403c86f50e7626dc1a3846d13222a4c10f446da4a601b426443478d1a27444e989a502460bd48de834719464c6441b88390b362e8222ac0791322065e4eb868d032d01b64eb860913aa1a3403c806d1322065ea0c89b680db01e425f89d7035e2744281806d032e2692036c1af13a201e425f850300da272c6988443139901b64e8884f08aa2694a5d806d106111564eb8197973626da066c167032e2694427846d132205c49b28185007e115400980cc88ab11b44c88171030a4d9401f884f098e2284056809308a9131e2368991109e0c5c19b89d500f20bd44eb87cb13a626dc36b84c723d62722236c9d500f20bd425e89d70f7227443e591eb13a627242cf94dd136d059e0cb89d5097a269423b846d109e06dc58589b729564ecc4c8892113fa31ec0b341b7835606dc4c880b713a1065e4db860921aa274425c85030c31059e4eb91bd0a12065c0b389cc8c33275c4e892d51736264481789a48c1326dc30c8609035e4a2c4c889d7236e42344d246098c3226dc30489d3251627442818079097e275c5cd8935134918264e88503136e01e425f884f0c12275c5cd87f3134918664db884f21ce274428188cb13a61c9c30489d725aa26440b88619282d232e87389d10a064a2c4e889b7109e275c96a899126ca23ac4658a05015a29ca49ac44f1a62273222ac9cb13a2061c0588099088611544e69215139118662f98619052a2bba475c01b002a05c442788a0919751e40b8918a91571c649cb45498a92258a435c72d0de5217615c82b7103d20f673484131cc920c60b8890e903f53bc378481994c614cc11c824b1e35204626e83f507f212a45914807950650b454947ff9dfa3c0c6be88731d5d1d4e84890b10ea51f2e949923f0a321f2a3e8c8071512092c1188d948f9701e44fe80b9149222e23c7c1bd0e6d1df608781888d9734b4650824b1a9d1a767778dfd1d5519d6378869706c21b740e887c48c9f34d468a824b1931190e79f8fe50496402a30fd08506c21a5c79f88311fc9186e6ae82371b2114ce42e8a628a5f21ac166450d903e39ca272c1bd0ffd130e39693d489832dec63e44b7a3021116231901e849332641768696847f0964333419f80f2047c091898c8327187c11f82430492323a0c8ca3d0b8901e60c8897b00f2262c0c9871704461c544c48719130a1b640cf8975055225dc5c78444864322bc378419f80f2262c0c9871704461c644c28171033e111218bc17126ca186c0c24193832225ec03c898b0db220f40c98989062e26149168977055225d40b888eb272d0c5e0c98079131620f428c8917124a285a0c9c079131620f42c4419180f2507c4c54079832225d441e819312f6130403c80b713120c5c25b80070a0648a218bc19312f613040c8897500f202dc18b898880f3064c4bd8321062601e2190c979044613040c9897b032225d4190898908b625fc14984c320c6139429789810a1a25f2190c19312f61cac19094ac8a5f1184260450da25a1ba471144e58982113c11144c386924874261850d000e52842368503069a113c4bb8167130113060c9897b29ca26120c9c19112ea25e40c989850172088c1458b64832725e419a8363032225d437a851925aa064c0de95410a0a140c4bf951b000d064e1b1851909ca06f41458ef30e4e088a0c8c97903222614260819312f5064641e852f12f60d4c0c8452f8a5e001c28184b90efa2e6c4c489ad12ed14be2978489131114be19a86d71f5e25dc8bf849f16b113064bc86f5130a)) (q (ReplayFast.packedGroup 6 0x10344cc820d065607747768eab1dd63bbc2a9865a83bb00dc04b80c1030a07448428001022209544cc9061041a0cac2e385470396225c02c804b002a077424b846d059e0b4c52582b1119a3b6a236c09701824214000811104aa2664830820d0caa11b224bcead048a3aa2236d30f006e025c0e580c1112e06148428001022209544cc807f20c2083419584f300b6015c1e1835b08da1a8c39d87b517f511b6842803720e22fea0eecec7048a3b8a088c037012e4c3c0e5889700b2130c102820f052a084c03f809703a2171c0e5889720c21b14842804b26a62fec83884e502221ddc4f3833d06ca25ac34e40c1a10a025c01b81cb000205fc06082550e1a084c107820504b24c3c0ee84e502220a545968c1718d6103459189e706ca28bc77541dd812e00dc0e5800101820954386820504b214448f5808920e62cb4a6784a522421c4c34b864e818342146498999058642140bf80c1012e498c57140c3a0d2533c6348c71047a31e2060c1dd18e10016060800501850c5603d831487c31ce44a943a98486358a1c5c245049e356a17cc24504723a0a157c2f9055d0dee1158d9486e33a1c1158e8c86ab0d5431b888486ab18ec660401980320be448c885313d50abe3d882af1f890be63d8824504563e4208ec11d1fed0abe11c8f6c80e71b44428400185f20a4c0398c7118e60abc0008097044e17742ef94ce85f30a4c15780010ede421402080731cf2025c0e5872f251a061418982b920c221a41c58ec704ce0d347628ed300963aa49f782d30f2a0f0c3b4832b00a608346b94073855e0a4c00082f9210a26640208073012e072c44b822720c2171c8ab83132942078c136895900f235e41228eef1d5639146ba862d06e10be6157817f00e6000404b81cb05262e9483994cd165a26640ee82bd0a020e2c136941483bb320c1228c7880e70004157829300e642144cc407380020abc1498313210a083404b838b044e171c2ed832b03ee01cc1228f051d5a09b46768e4880e7025c1c5822703ee083484285db0656171c7778eab04da33b47224001855e0a4c579829700c6108420680011d92304474f8ed91dd20c4c1c58edd00e635d410681f71dd63aac2ab83e30c7a16041698c150b4501ce074802b07ca0774755804f05a6528c03941dd83f23bac54c82751ddd00061498af3052e1034157842100c630cc189838b000208ac75c81dd1ae203a41f282f91d4e07e475d8a9904ea3afa17cc02b009e2984039874f0ea21e5c3e681df0a4e0eaa0eec20d03ee3aec753855707c618f42c08a610b46200440187970f9a1d640ef400185262bcc1578297081a108476682f90c52192c3208ecf1da6155c1f1857d0a362a642d180011ae620040fb879703ba3aa217cc29318e22bcc15783131d8e31cc2b98041038e316c17c820d03ee3aa41aa846d1c810d561498af300c63b141698ecf0b023ac41b1906f0f321edc3748af705f50be61498c73055e2bcc2b98c7118b605a414b83131d8e018c9ae84211d9a3b141c5840d1ae60f941aa81f91d520b4c027802b081a0d8c1a9834d03b22b6454087950f321e6c8f587ab0f9a1edc3aa8ae1038a42941d482f90eea01ca1aacd731d9e087454c82751da50abe14982af063f0c7c1aa8243046e3ac21aacb131d910c7e5888ddc855f0a4c55181ba83d70284005881d0c5d06ee0dd8eed1da2090c6f041bb8376093c54f41bb9d92091c6ef40f5a3d6421a031c73103760adc0f580f5039a018c04a817d063e0c4c149838b052e01040118a9b0572444c210841f069a078c59082b1055e192c320942f04390abe2a3854103c60a4c1c5834d06aa189c395942f043a165c157814707c20dec5ad8bfd162a328c5ff43e180f2114c53342af85260c241bd82af00f10c260038a1b055e119c1e18b5d1946300a157c467044507ae0dd829705720adc0f587bd03760a5c15b8063062607ac15582ad008215cc0098185070217b40f841eb852e17b403181bb0ae607ac15b8297030a0e04149871b0dca0abc1848ae718b50c2614b841f12720adc0c281b5015a108418984a903ca0c249f883f1043a130c09f430983ca2e5a157c0ad008207344328473055e0ee484289ff004507ae0dd82b7052e018c0c28381015a01042b981cd0526192c32085eb03d6125c25584a926e20c241579085172e0f8414041eb8bd6129423a84730e0e008c0f58308892f06ec15b829700c606141c0841f039a42140558669092e0c223a5c2a5056608ac3a5406383760adc0318a9b0311207620d9099118e14e609e811280c7207414b85ed03761cbc38d82b70ae60a4c0c58387031203d400e81cd03a621c460282b10a82018a10bc2170a7120760dd82b710c5085e10b881c91430ac400d94cc83770a4c0dd87b910871ba447447f38c6e18f47d347b983761ba43b783890526325c3b8cbdd0c1d1dbe14981bb0dd226620ddc38903761b943b7908503751dbe60f81bb0526064c820462f812e48320ddc1bb0c5d18e658688e88c5f0a4c47688e9012e2f7464b907303a22cb42a392a7069a02ac1c545ad93ba16b431c862f200916b62d690028e0f128c23987068e6b29ac5be471f93da255c0a3463383ee09ea188c311108516b63199008899f17cc14b43b7899e0edc1d885ad121904be09795368ca7170ca9346198c3238f41228e328c33) (q (ReplayFast.packedGroup 6 0x1bd401c81390a323bb401082e48073071c32a856d0b5e22442f086f6800700c46d98f57008e01647d386351cd233b449585cd000602347be804b1c5900c67ab804700b23e9c31a80050bf208341048fef1fae01d47f180391cd209fc1108030807300e448e407586d21a7201cc0550bf20014106865500b23e9c31a81c71a3e0d44049862102e600e44e983691fc63fe4776819d01aa0ee438294bb06c101667d380050bf2039c07080e9051230ac7168e691b663bb4049862100aa083401c865513ce48240d789552495011e03a80471b6600141038fef203a0fa402c8e6919da24ac2948003194901660238db3000a081c7f783e900ea016442c8e2c80b3001403a80471b66080c7eb825700b23df403c8071021e009c7494075808e36cc00280e501be38b47348eed0302095c74982031efa009c7eb805b828a01c2023c205000900f60da80011ff100e601d81c70126188401c955527ae0d4c0d6870c8073492c0da8314806315f400281cf1a3a34849f480510f2a1e643ce87970f561f9c3df87a3064e3fdc1618e9305723f3416980ed038a0a9c29585310cbe44bc9fd89310c021ab41e589a900621f843a487a11072094498480d9052100c60a1812a805b010c92a400580b636cc016820f000a016c6d988e911da06dc01b850900aa1b12016c00500b636cc7eb80551e6a347c691802d1d2600c401c809d008e01d489381bf1fee15947f483ef278200f49278481073604b4109816111d205f45e94075800a09a47ab8f350f0e1e5c05d404780723cd40168e930062001402d8db300aa17e47f7896b0ab215f488a878d0f220b343b587e70b460f741f18fe9007a15d41e2924f073611dc0a080eb01fd00e679a802d1d2600c4041800500b636cc2fc8667006e0d4407580751fde25ac2ac857d222a1e343c882cd0ed61f9c2d183dd07c6492c7f481410aea0f1423b80fe805b3f5c02d8db3008e3fbc06d878700ea016c6d98039000a0154134839b1eae03ac0798fcd05a60b443ca802d0f56509206dc0471fde016c6d980051fae3cd43cb807504d23d5c05dc1db17b101d610988ec808f001402d8db31e6a165c2ac857d0c6200b43c887e70b42168c4f580471fed00b602a8f35037e00b4716818116c23af2023c3dd07c6011c7f4405b80b63e9c00280bb04ae3cd4002825d1eae00a47be866700e201641088fd680e3502c3cd87550b9a013c03a8071089a11941fb40bb9e6a00a42fc8fef12d615642be83e926bd016e0338005050e23b49be8005050e23b432d8005050e142447488ed1e6a03a40148d1f1a4629f41f280bb1fd210743048eec800b3cd406d81fd11da00146d9802900973e9c31a8e69012e016c02c8fd700963d5c67685c7044d012e7d386351cd210c406e85f91a3e348c07e843b09f613f4591804a81fb513c4fb405b8c6a10c406e804d07d501660a28e9303023bb2025cfe901fa08047f7400587ae036c01b81fd11da3e9c0db8e690bf219540708431261e0eec91f89f5000a16fc2e089f91282452c05b8996800b39a40fe8fa701c217e406d88ed07ae195498783bb086248fc4fa86570096016402d8f5727de1e6c2df83330ec627e406080b70009170601b85c101110f5e06d803703fa3e9c73485f901c210c431a89f720aa10f41dd858507ae482404446c59a3e348c434909e83fb17e43628db301b639a40fe821312d63d5c67685c70b9a07447be46c59cd20a4c06f8f35005239a406d86c50d8e10c402682531eae4fdc3cd87550ec601c40028141031a06f477646c79cd23df40488f35005201342188927017e3d5c3b081ff0f1644547f746c5a41201e477681811d2605147eb821103f63fbc3d98f568d4706e477640db91d2199c7348e2d01b60234734892b04a63d5a03bc3c307d201dc17982f50f4a0a4203bc0770b4e0bc4402452da11620b427286ce8383019c7f781d70b020f240e0821d1fd21e7484587e707ba0afc2d185551fed0fae038874f0eaa1e5c3af87e50f4e4fdc002852d05223d5c1a182671fc5041e2e083eb20f60c1c08390a88d3b0b54599467785aa1604592465b84d23d5a327d1ab000d11ae003880908d5030e16180c30c771ba49d545d1958a469c5fb40c38ade17440618637878e17da061c6e70586107c0c080c28c27323458f8aaa8ba31ba42f9803f05861c422e7c4a50e0d142e54a8b411686488451943fb8156304a0f7c2950a8a184447981ef04fd0f1e2f685d30b9e17a42e8853f0c261444219856b078e18dc28583fa8c6f01042888521093248ca2b5c17f030215aa317c52502fa27621e3c5d10b9e174c30984330a2217b42ea85e924620f1c83584d523d640cc0be875328a2128c58f820f07e5184e2e985cf0c264a842f685e907fd0e1611583848c3339e45758ec68c2717b42f48584886710ec21b8433093a05f429045eb8952297c8544387870e00022efc2950c71151e0e38c1e8a4f183c4cc451b852a23a221fc45f08ba051a1a8c037012610fa0d4c51702e20d440d444e5893e4a9224bc6190e8911b61218e3a865717b433b86810d8d07762f985190a4a06e4819851f093e40b41258139051203343118612822304446dd83e91ffd04461f28d2a818300040609085022209540ee82091331077601b8097261e0304000811104aa07442e39061210a072c44b80590096) (ReplayFast.packedGroup 6 0x199c05780ad2412046c0b881af00ee28b48b3853d1409046e33692091156146433380ff023604e403c8ebd0302047445182f713f2112c4f1411d91560c0408b411ba41203fc08d8701115623b4143846508a62ed45db8aad05ee225208dd209115623b414380ff04462cac2268bf717ea4e54562410781563af207fc5f3011503f626d85b1215d03ce34b836108f903ae90483250e75039e51c80df1469038639d89ad0f1d037605680af1409036e152894d046e1de206cc1af238a2e12062c6d90e3218ba05fc171216102f60ba81268177073416540918cca0ac434382b51809023643c8a5c81170a5447640898bc2154203bc13504c24d5203ac40123ba1484132953a80b307240f4849080af173c2804047808e0f946cb822b1b41012e02383e31f8208ac7c640479f7608ac7c4403da3ca482401e8721008d00f628f920900f24a4c91f803d10d622ac336806d100e02e44f289f11342271ca23816f0efe16a425d800702961c3c5078743144100f601e806d252602e491f8519197a012a01ed29320b218544b082950d3100e60288914801f145424a8712800b37dc11d8f4c8007003c001803d001e00e41b19209000600147fc80478e661f2a01cc0030c52003c0028039021a0f847fc40398072000e0018ff5008e098c7d3800f0a32001445581391ff21cc4125404b941e29bc4d04047801e22ac7f1800f000a011c77681af100d011e351800e807b1c847fc4039800618547fa400f9ff2003c395800f1ff200041c08fe3070e3f5c002803d00f20a4c7d38363007223b448181811d2605146d9820d03ee3fbc7ab863d0ced00e6002800f1ff200040d683811fc60e1c7eb82931f4e000c7fa85db04e209ac7348f5700a20b549f9879b0ec609040238039017a022c1134047940e26bc50082e305560ab40e981d5056e00740f8403980063fd400782711cd23fe400083811fc60d8c1c38fd704d63d5c16a93f30f321edc05b82fa801f3bb47fc800500063fd4023800f00da264430a81ab043e1c544ea400f807206dc7fc80031fea003c3818320801f00e47d3828b008e3fe4002800f0272266c50481ab00f21c9c50382f722f62702007c0391f4e0a2c02381b71ff200140018ff5009601e45d386450c2e06ac4cb84490886264c4ca84dd010e41f40078106809700e47d381b700063fd468f8d23028206f40b8905100ae012c6f8405780063fd468f8d23028206f40b8905100723e9c14581b71ff206cc02b880d0e75015e0018ff50097184424885df0de20754448404780063fd47fc818d037a011c7f1870900723e9c125802100960b3c1b0404b80063fd40238fe304f239a41378f7d012200e40028ff90e1209d47ab805103b21e6c3b180bf085a1e543d5818d1206060474981bd0c8a3fbc3d98db306c205440ab80031fea1844137890303023a4c4768275000a012c25783db05d2352c15c811d000d012e0ac80031fea347c691876725be1a7c7e6841701da44dc7fb4047831a06f401c8fa71ff200140018ff5008e012c02b836906863f5c30a815502ae056c08d89b480af01b438e815e808f0014023404b80960a2c1a1895b141900e600280031fea098c7f18039031a06f40c680470096201ca30945c80972c240364047868a0cfc4db403980063fd41328e6904b23df4048825f1eae01440028d51017a16043b08fef0e8208441a78fd6800b00e40028fa700063fd407380e101d238b47348db31dda024c13c8fe3008e06bc9eb82710c2e1894476820d1fde1fcc5c14047800a3e9c14680031fea00147d380e11cd203a46d98279008e082413888ec808f3f5c0028fa71dda039c71681811ff2038473481b701d236cc1a880550072000c7fa8d1f1a463f8c1b480470c8a3fbc30b93ed096e454c138827707ba23b47ab82d50b021db43ce87e70b4e0ae400c404782fa414402a871f0ce6287421a8b7f084602ac08593c107da0ecc381873b0dc6135a01cc0051f4e06dc0018ff5051a00e413888ed1206024c77681ad02fa06047fc8387070203a47eb8fe31b6607dc1a893d71eae185c16a8137078500e60028fa71a3e348c73480dd01b236cc7768e2d1ff20e04120860f0c650016149800500063fd401c8db3040a08fa01cc0051c5a000c7fa80d704ca39a2002c0051b66000c7fa826501be39a2018d209044500160018ff5000a3fe40018ff504b23df40188f571a3e348c131820f04ca08141098fe31fae39a479a8fef05aa014404885590b02077c3cd879d0ec61f9c01c845308ce119422f80c50b4a063435489eb1fee011c34b862511562c3a023c037229a0b8c83f8665008e257499894610aea12c402b83f10111011e01b873b0dc62a445a7901107724ad40b9802280733fbc2ac8f7d01223d5c0288fd71fc60b540018ff51a9a44bc1e183e3089a27ac8a682e31fd203147fb818d0aea19944ae8b828063000c12f8ff4800b19247fc4003800a000c01881f300b100c6001800503e600e40188fa68073000c00285f903f21952018c635000600140fb81f503f207846d98fd700ee3fba001c0050bf23d5c0238fa70c6a01640188db32816242c3cd879d0fb61f9c0018fe306d23f5c1058fef0caa07041f488770f664fec20683f507621554235400380063d5c0238fa70c6a01640188db312160d8c00285f904da3df44818e050c42))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe60f8543020e0a4c07f8000820f150c60f812b0626041a095c543183e095409582ff0706069435c86430b3a2e32095c255293a1ae4365860e824f4f8c378410d821a1cbc0e386f323b219ec08ec4c70b5e079a08dc24f04863ec2088ce271c22091471a410d983e0434149800101fe23b2086c08b052a1b32083c39501ff1dc447440f396c630241a48ace81b7036c00140e18082025c0f689730be2129430740db8646345c68a82470c1e389a06ccfad227e38ca063c82f1719031672e82391ca5024644880910cf61bb205dc07503a60d6445a81c703aa232404881e90d4a02fc37684f10a7e52ec011865107b20adc96f818f0176138205fc1c705860ae4626409191222194377408380ea074c0ea81c70a2a1b649cb93af0dda17b433d82c310f2154438590dd0b26087456e818910e213f403f811280eb0e040004017802e0e242db807500ca020c0c082c5059a05f405780ad002e307c2f6841f0dce42c452f8b1f06fa024205dc5bb00fe51a2041cebd002e000403a949d00ca02bc60f834d15ae29fc0bf86e7017e42c203ac01700ea0e1c1c188e480eb0e1c7524065802e0a4c99f4017802e00e4340807517c201941954075863600e2032c06500721a04166810f022a005c2f685f517c224442868cad0e521b9406d933f2516122407f878f01c205c485a80c70772375433987570e02098c178860b078617fc4d58467161d019601c8681002e17d42f68c1f083e0194372831b059a13a4a67406586360d6201cc01701fe00e4032873b00ea020c06c878e810703fc99f80db002e1b943748c1f06be4a140b8847d077242640c492230212045438f853517c214ec1078211066a0ce41fa8817116d01d601c80ff00ca005c37286e90bea17b420f808300ea108420f8c1f015e03cc06288bf01b202eca28889705de08441078b2107ea1c0438f8777291e0cd44c38b05158d036608780d881e706040de80d98632514203ac73b183e0d7c0b88c5b0346060403a4083883e2c7c60f83fa80cb4e9c0418064818b533c05fc8490549020e36c86ed002e108420f85ed183e1034472838f09de02bc05594cf245a072456b820f04221ffa032c065002e4e9c01c85f50bda307c472838f116a02b4057861f060252ec6028261017e1b9c55590b1058a020c43483a305be0b8437d83d9096a0ccc27040bf860252ec60288b50dda2f8416682c71226008c411810f05c21bec1ec84e10c09019600b93a70842307c20688e5071e02fc37380af018a083c0fd821100ca00947a28f891e9e21cc6cb40c594fe2f84656883080cb239410781fb042200947a282311e863c344398d8a807300e49d380650072005c2fa8c1f083e40cc29280c50c5e12640c0817d0dce02ec44c82cd01b2084418083610d2e077479040d98072019400b85250302107c31786e7059a02ec2fa90330932307c0be889909b2127c24e84212446031428f80d9041e04fca2284c281b34dc40f2830104320d8434b826527363a5c6df8e6f17e23d72032c8df0073005c3728065007101d625384a509f22c7c06c82650ac501961ce85c5083e15aa01cc075002e1b9437485f50bda03fc60f8039083e019462d883f12722c7c290818101b30b3405d821103f61c1a032c0170072108420f80750e321b9437485ed01fe307c27c8aab059a02ec90480af015621a48f5830103c61a5c1b08b97050e0844107811116563be43188ef480731c64079807501b600e400b86e50dd217b460f81e106022f8416682c7024a019403bc40529ed0196352933f00ee098416f8ba507b20194109925080ef0a1489080d480eb00e438c80170dd217b407f86270a8a164c2c7858700ea4cfc1318077080a03cc1809245085e208a03bc0750e32036c00b86e50dd2307c28080f306020b340bd873680eb1c6407f8039002e17b4313858f0b2615043728c1f083e297c03a84a7163e0a9413192450d2e0ac422a824880eb307c00b841f0dca297c38c80ff0bda189c2a086e915560b3424382ca807300e420080170dca1ba460f807514be01dc81d82650c2602ec057896e80ef307c20086e5093a128c055852080eb100438c933f04ca098c21c84b1095e4914079403988021c6400b86e50bea03fc60f83bb2aaa47748fa851d0962128c4538433267e182c1c982610c622e0c23e40178cce23b400b8401007222ac03a80d900ee0eec8fa8261096212bc3e28181248a293203bc8ed04ca098c21c87c5096212bc9228696807303fc2db80170072100439d86d9128a199c60f8106802f005c01cc6810cce0c6c29740178b6e03fc00b873b0db21bc4343867b021a1bd4476871f0236257440c85e100ee098412d87d3086200e419a8b5516a6119c4de403980061e243168038823714ec19a875d06323d42086cc1f128a199c39d871f250a0d7c3e281711646233c03b853b0672231443a884480ef2574046401781fe22ac08d801711da199c05680af035e01dc8e28a051202206200bc11b1d7a199c05780ad1156043447685b7128a03fc0be81810a3a033400b87d301be1f44107807f0106008ca5d8116802f307c9f68603002e28fc33084eb0b75046e08d81af1d79046e08d8667115619d4180852e823716dc4a28667183e1a1c33d86e3023647ac26a817d030202ac0d78b23023a100c04185510b76243208dc8ed01fe) (ReplayFast.packedGroup 6 0x2f0417b84cb051e06e457e833910fe1a3c0918ded0f821f0c3fd866d0f5a1fa489e881300d61bc437682d7236a052414d829f053a166c07c87470596062423b8203210e0754842874b18b506e600f92851785007e4ef8001037206fc5e08b7124fe007c55841bf800206e45b8930910761f1ca558bdb156106e600086d716e20cf452981b918be2f020dcca5303722ac40df89ad15f906fe0008b710dae301a0dcc00116e2047c5dc41ad85120a2c4f041a5835a2ec49048a4f03722ed49418aad034a2ce20dcc001035a2ec49048a4f03722ab45b689db01f62e8c91f8bb3051e01f459c41b9800206b45d89209149e2db417b89db123e4a4c2e2839d147a2ecc07c8337051e223c3e1913d02922be48f08b39290e2eda0d6c001037e2ebc4ed81b9176a2db40d68a4f05ee146408c868916721dcc88986f10db2434c5db41bf93b6405c3fb87c7000206e45da8b6d035a293c17b8377167106b60d694ab155904168a58105286d06e60008489175e2db480b87f70f8e06b455689db167206e457c888121fa2eda0dcc489175e140c4a78b9b25162eda0dad4bb121d06b60008b39031a14645b682dd035a2edc96a940d0a0a2ebc5d1846f02321a2418191ab0be600748e3909f066a1d720d6c91f114a2ecc23389da834b06945d8928b176e46dc8468af8834b00045b6911f20da1fb480b8489175d068e00086f10cf60b741628039033e14049d2821504ae1bea0cfc4a717ba095c4b8419da022025c09e8944831f0bc429b4161825213141788c8882b73b545c58e7882b336641f28fa282af36bc20c8d5e82ab00dc01d88e882a3000453480cc829f3c8c1f484cd102d052e47481d111d9050e0b88756827f21a4445413580021cd422e8b9482570a547d6412586860cbc1ba411387aa341206dc0db10864eaa06dc0db1ac2036c3748107a0e6109a06dc00105ba0b0c06d80b481c321bc69640db8a9e125a068c001038e072c01c40c7829e062203ac27b04fa034431340638dce1402000c00100c601d4149906480034b0400081b900c502ee12182470005020e47488ed17ba325c2934063852604ac0e380db052e17b41898107036a06b4041807500c61b94374871b0e560b2408c80bb000e031c0cf80e113822714088c0b7131d03860708a09133646dc4d740e18a06405c3f6906d11260384a5940c79a76049205dc31301b6020c03186e905920464395871b00ea041c0d681b5099e0a5c1b180bb028e04444f980cb15922b5428187fd1d3102ee0418313020e036c03186e90592060438d86e500ea06b414680bb08ce031a05dcc85042e3384820408386260d6408381b5116a1ea41c68337035a036c26782970106051c111857f022228c45648ad30a06405c16c8fdd0786457456a408381b6044c8428cd5052e02b420f8421116a04ac189838d020e06b40da8025027e0a342338cf3026a020c05d8bff16b62c548db8ac6827f0a5c66a81070302107c21081b500f2001c09a822b0c7a22741068f8c826b060467984410dce02aa089c0b501b60a5c0958573038e0244189838d04de17b42a081d3099e41cc45a94cd022616ec133801d01860d34450941f04da0d6408381ad17da051c1e1857f13e63d7c47386ab179904ae0958293267e1ee4472412b8526036c14b94cd003a030c095838700c60b1a095c0db210a0dfa07fc0ff00063a141178e8a82373dc41178f988223088c54e8a3113850436086837b1b3d043611c82451b1d03fe17c837081ef0e2c6cf40e1a8b6224a06dd41d27320a4c0db80ff070e000403a872f036a06b407b80db09ee13c427f86dd0dc61b6c596860f031218e400982b7105e075499e889103ca2cd42eb86a70c46164410e8605027e0fb491183fe81b703dc07f872f00ea0a4c0db80db11d2049c0e980a102e621a483081e3050625bc94d83fe80a7014ca1f90ac81b71bc4336951f01ee41cc07f8001036a1cbc03a838705264e64a0e80db012e05f40c087b9249a038408681e3098608742cb83090222405a086c09720e6010415c94032562297a07bc29311da043437882b901fe0004481818102fa010461a81ad036a1cbc03a8387036e4e64a0e80db02360a0413d81e30b26124430e9051095a03dc01180ad07fd046e47682b9105e547c3368903186a06dc0498621077203549eb805f043a09f42cb858d0612124480b85d902231fbc2d4847b0742108a086c29311da075448180ff000206b403a8387036e1b74448858d03ca08745cb827b0c464f8207fc29301e704ac46140db821a051c07f80f3283a0a4c9cc8c0916c604440d68a07159e0a341a4845317e6144c095807501b6338430741118002418a083c0010729036e03a80db02360442079c29301e60e1c46140f3918613b407f8075110e1c6c39580f281ff03fc083829311860e1c03a84ed0e36075444381c7171a031c0f088c9057209f437885d70031041e149810702572f9c24b410781fe0a4c1c3800100ea13b408381350256036a09ac38705262fac00081b509da01d407f810d028e04d40a1811b025701d41c3812a8287044470b828d00f227044cd82f50692480c8ae8a08826b0e1c14984ed00ea03fc127811102571c6c42e80c6820f0a4c1c384ed00ea000483980ff0d5204340a381d101c214fc2ed85dd001e2e3437880db0b5a15a4a29813d17a9)) (q (ReplayFast.packedGroup 6 0x42345e440cf807e01ac8a48ab680d748bc00f806b02ce209c0e0406ba45e01ac00f80cf08ce264a067c0cb019e0bdca47922f003e037623389b8819f48bca30801f08ce25f2035c629024900fe035803f003e439c065812101ba2d044f1839f019d03760908629007e007c03580cb241204bc0958a33039248dc06e412f825e032c01f801f24120484035814915820bcc9298a228293048427380ca825f032c984883b0f8e20e486b88370fd20cf434681210c5201ac01f801f21ce04bc17b9481223e223c78c412f807e007c90480cb00f22f6c50a412181960484097803f003e1bd405c81b902720a24546412f807e007c06580b9167d0486035803f003e439c06580b91789033e035803f003e439c0a48ab4807f00040d886290dea0c0c0e78001019606c431486f5060600fc0e281b1036a1314065806b11a6235c59d8a950a06405c1a187e3101632fc47a90df0fda1fbc41c86f90bf617f40b4816b02da06542d486910242061201fc001036218a437a8303025e06d426280cb00d605c49b28185007e03e408481cf0fe244f487081dd15b21a6c18289b9019e07320eec001019606c431486f5060607140e7d0170e7907163fb87c7179504be00081b10c52032c28c812f00d61bd45a083352a8106c606581b50a3204bc03581cf16821b5c0e289e30362494c58041c5839e032c28c812f178a071455a41cf800232f459f81b5098a01ac37a8303177650342818ab317362b2a0dac0cb0a3204bc03581b5039e28cc52b82230e4e076619a8ef2839f06d40658519025e01ac37a80212956073c1a181c500021c9c1d385ab07f9073ea5580cb0a3204bc44d88e3156906d60da80cb0a3204bc03581cf2956226c55a9271222243d49d9831d09fe1a0463788ee839f119c03c41b5800218a437a81b5146650341818a50836b032c3148519025e01ac0da873d281a140c25c8b412126501c56c41b580021bd4181418f8516063a06ed25315b101ae0358cbd019606b406e412b819606d459f40dd8256032c19a80dc839b114c0d240dd819603740d7801f035601ac51984c5135a063c56c412b819603740d7801f035601ac0958a33036626b456c412b819603740d7801f00d622a42fc812b0b0a227c5c281a482571c9c0954125803e227c36481a481bb01ac24480cb039a482400f81cf024a0bbc904801f00d60e9c37a84e306e61cf403586f5074e0bbc27183732412007c26f81410972503428189b92126037456c810f0cfd073e06581cd2412007c54a833d039e2abc25c85031a65073e244806a839b000403580cb037a073454a8a332322423456c41cd81962d9400080cb0dae01ac0de8a1519724234542406b819601ac09780b9035e48240d681c9066a2a920e4c0cb152a469c519406b80021bd4065806b017206bc5e2824b156a2d945a0406b80d62f1400f816788ce278a035c0cb003e24cc5a0833d066a071455a851702e206ac4f18a570512131481585030a0a2ef45d5816700d507160658b41066a0cf400f816f16ca4b5424985050f762eac19881bf8be608bc00141b9817200c20dac28f13710376233801f241228cc06580dd08ce007c904839f1429037606e814902bb119c00f4149a5062d04065920914ae0a3c36b8cb915510376065828f025e482406e887d151a235206ec0cb025e06bc1478317066e0374065812f073a03e4904868d0cda44d40a48a5102ba4b4ca6583c082bb482406582f32292288a0a4c2f720b903760d79070819700040ae814916de0c0c00080cb11f205245b789c902e2145c06e801f000211140b38b7a82930004593800101ba007c0a48b7502ba2ddc25c850317362ba44d680ca8293000406e801f202e1fc489e80cb02e223e40da88090cda52ac520814915d252ec180890f022a53520dac001164e000407c80cb02e206e45b5918301ba007c25c850302ba2ddc47c8b9b036a2ba20dcc00101ba28ea065c00113922a8406e801f164e05745bb846725aa2dcc281850516de2dac2f980cb27bd057600089c901ba007c47c88a51179037600081bf16ee057406e8693211a2ba206ec00101ba2a845939209148206fca0c8b7682bb00040ae8b6b01ba2a8490481b9148106fe000815d16d60374550920914824a2c0dcc74d16e90576000815d01ba2a849048a41023e48145ba81b916ee47cc59341b98e322d1a0aec001139248fc06640dd80024a4c5b989c90b8a0e740d78109160e000447c80dc825f000437a86a9025e18a439d801f038a057405b81c106863bec0df810f21ea0d8486d84fd093a4cb20aec629130d04be0e281bf003e04bc54a833d1fba140c0dc412f8dea06fc01081c5003e02dc37a93b321ea05d418c875b2652000487a91c702ea05cc08793b30eb64a740ae829506ce04bc1b08965057226620e2d4ab037d070600f844f034906fe0e086a90dea007c28581bf03834c2441d87c7067a0704407897c83831b5c19e8c5e837f05c400f88d5146626e40df834115b252ec41881152306117459b41bf85ee06fa064d14b108e50dc064887a837f54b4a8741b9a3562aba035c4510349007e59e8929003e2f0c0358589178101ae0008b7113be0cd4000806b15622dc400f8bc30db205bc19d859915fa49ac5c7814722ee0692035c00116e205c400f8bc30a2a24a436c89df295622949458a53028e) (q (ReplayFast.packedGroup 6 0x7a44528a0f140e0cd406789b3036646f403c8839020a435c76f899e819f219c0648a0b03d2229450786d7067a281c0678007281a405c4cf8ad10fd9033e50381e910ce032450588a5141e0cd406789ef0a0a12341779138819f281c43380c914160edc0b4931306d503264e28629019204a411086d900f207a44d982f10516281c19a8299233603e400380cf046108860f4828b025201e431480c9140e271419a8abb133e05c441588dd0db2099422d8cdd13de0ee41104129940e04a43fb87c703d2092ca2a89c4849707a419b91ed04fa267a094c461202e092a064c12900f2193c5038a0f025201e44338a0b089e27e4064899f281a2712125c007003e116c96b89ee8253281c50581290443113c4fc4129941e07a413d812906860a044cf41298282073c13d82210252281c2628a0b03d21b244cf811f07bd08865058a07089e27e40e78141025207a4110824b1df609849484221839e04a40f4836504960882140ca071416113c06989f8825307a44d98129138a0ce419a8fe4825301e44d98a070252271426288b5000e140c5cd835f141d04a619b807903d226cc5038a0b0252267a13dca0b04f6281a13ec33b138909ee230845b003e113c4f7903d13f109e63758e71194d09de1388265267d03ae23784f50a71030e28c87dc817313541f8408b9652030c05c808a8003000407541ef800207ba13ac001098100e6000803884df0004329415f8002057a08bc001022d09ae00084c8819b0004066426780020d1a12dc0010f1d0946000880680db0004036421f8002087a125c0011a6109260008a02848f0004181424180021c7a11fc00113cd08ee00086968473000457842378002292a118c0010ee508a60008b8284430004aa042198002236210bc0011119085600090d08403000444141fd8002213a0dec001037907c60008b7883db00045bf41e9800227520f3c0011349077e00089b683bb00044e541d9800226420ebc0011711073e000873a839b000455341c980022e720e0c001172106e60008b9e836b000459841b18e5a1bba061c295170e2ca430b829518ea48fc05c82951652188448140b9800206c4325863f262e00f4594851f003e193482c923f240a40cc24e84d9086e13f433e867901860624310845911b202e4521806f187a13346c182291b2506c6396829525f506b651483e70a9105a62f98169253602560b4809500860a5427f817d15e6418432a89092a3e477a0d2c17d15e505a62f9816882db00040ae82dd213105ae63690ae82d3053c40d8127029e146a0b3c4db1029053e0b38579038e053c0b485af112105a614a81670af2071c0a784210caa18444484167829e108414a88ed02c3025c596414f884210740218939029e128c23a846f02ba25140e580970bbe008c94c807f26e90576237813d210d053e20e81498a0204d600082dc824b198c33482c88243053c1fa801e82030d9409a40dd80021a5c1b0888681971954374865880fb2bb445587190ade1b7a035c491033500fe19c82f31fa5007e01f801f2386007c03e803f1136229200fc07d007e01ac559801f246a088a00fc06b00fa2acc01f8925019601ac06e8bc5099604041e182f30d1e2cfc19c801f035a0e42080c03f00d601f4559817124d206bc09240dda51600fa03ec06b00fa2cfc065833b007e1b6406e928b24121c645e2822306de0bdca42811f223e019c3c087af02020f0c34281d70e4a0a1ca46410181ba48bc01f40dd80d601f401f80dd25162f1206ec07d00d6007c05b80dd044624bc04040dd8196007c035807d007e1b6459f911f20da1fb49459017178a2eec05b8119193e033e34491132a3d01f6000807d031a033c0de8101019600fc38b81d8819f00fc38b8101019601f400f83351de602dc06780dc8203235406ec8a5007d033e1d3893280fb00fc82c818d061500fe000806b007e2f1c067801f241248fc52c8bad00fa03743a68bc880fb033c00f803f00d601f45e340cf819e00fc0358bc70202032c5a18937197a2f2405b91ef01022962080c03f13ca00fc55b803f00d62f1c22e8bad08a223f40d240dd807e01ac65e8bc680fb00fc9498ab680d701f403588d480fb01ac03e8a95020206bc00f806b01b90406035803f207e0c5a035c121020201ac492801e80d7032c14581490196040403583392956119c065807913c60bc4262868f0721052608091fb0241040603e899302ba032c03e8993051e01ac19c812110424a2c50a8ab50996332c6f6406b80d6040400f8467134d0406035807d150a22dc238812080fb01ac03e89a700fa032c08082a913c64a2c090412985160582080c121003e2084065807d00f20bc4090928b01960404a478b408203032c03e8101066a26e203ec12101960a3c03e81490252119c00f88212516295c179948d1465052603e812100d6288c45b8821003e1624580812f816e020687a89e901020baa03ec0cb051e0484035928b00fa2d04580816f05e245e203ec0cb051e01ac03e94fd15b1048601f89e5007e032c0908ab700d62c0c0948bb9168504ae1e393b6824300fc065828b00d62c0c090801f24120e749418a5901f22f24178812309964684067c03f01960cd45a1406b807e01ac5a180cf003e01ac090c03f08ce2792067c06b007e032c067828f13c9033e067803f00d6482452c80cb00fa) (ReplayFast.packedGroup 6 0x47c0b688bf03020af40038e211ee208b48cd411f8192033c37480f902e2050401e86d90a2a08c421090b109160acc00341158de2000ca8f82bf000e05bc08d403f828201b406180c9007a033c38b821f0516019c19a80f902e21b6428a803f022a337403b8501213e005c15f82bd0de2107c118411581f200f436c82031246005a01fc14100da030c064803d019e1c5c10f8067066a0bdc06880f902e21b6468183b906be02cc01f89af089e26aa088c06d007a034407c81710306069a07cc06d01860504064803d019e1c5c10f82f700ce06f407c948f13360cd4145919b02c903e6a47899c819301b4061803d0a322494064884101a203ec42a40cf807a4e5c36c86ed0ade050403680c3019e0bdc07c8fd9057e0b0411886d5078e421400b85f681f30504067833500cd033e01e806d018607f4452821e80db4a2c01e4067807a019c94580c280cf019c4d1803d109601b4059c8c90db253644ae88af0bea1bc2036c03d109622944e186a90192270422d89ba80cf00f442588a51386077c03680790d5203244e082f709961b640918461003e484c00390170a061dec3f8910100ce1fa407c88e10dfe12fc118406d80da030c90489c1007a02cc4d1835d131e02dc42580808167077c90489c100da030c15494ab131d01b64258589007b033c061811f007a01b465e80b30222051c08a828b16ca26b44cd411580da047c05986d7022200f44d790fb10761f1c06780c3197a2f2c0a34111823e01b405980cf018612240038cbd0972140c80b8b9b0fee1f1c0888bcb0785044606780c3023e02cc36b806d067a122400390170fda43fc37c868b197a04445ac812e8223030c2448007038a405a059c0cf01861a0418d8be10912001c65e811f007a01b44e089c30972140c80b87ed0222263c84988f5032a2c6c09d85f9016626f434d90b7087a007c24e83d5277a224445684571375044608f80cf01861224003803d138201b465e89c30d0252ac03c8111022a268a088c4b9031d033e067884b029a053c03c94ab022202020a7c11f00da053401e814f000e405c3f887e9019e212c34692210a0e134ca40898f134619b42cb8171297600420a7d1ab0232091c9098689117e08c40b4842b22d6177a067c14d023e01b436b833d243a20e489483350b7a033c03c414d823e00f403689c10dae0cf40a68c5f00f1053601e811f138201b48d58007295628044cd833d243a20ec3e3833517962d944d481bf025d04ee08f803d131a268ca0689ae825f047c01e81470d2a267208ac13b02e20c145f0869b05ce479c08a918304621884166411f825e32f4506806d007a271c5048489000e405c3fb87c7023e2684a2a89ad286104be01e812f023e2684436814d000e053c08c8689297608c40d088be829f0534003812f00f201b406182f7007a2824262811f134205c4a1889b5264e0e44143824702321a24118848b22262c340a7916a829b04bc03c806d01860bdc01e8a09138e0534a188606829b04bc03c806d007a271c50482f7023e2684436814d003e0c04a5d817103c2243c19a949502df0a1c8cd414d80da405c3f887e905ee13140a68abd0d6d053603690170fe252ec89e87e905ee13140b8886d0b2e0fa40a6848f0cda0042097c11f134221b4082411f807a271c504886d02f201e408f812f0185047e01e89c702f201e408f89b502de01b47788a0910da27ec2d58007208e28320bcc18d141205040de806d223e41b43f6901702cb06cc003411f80da28244368edf055241b406187ed202e001c2428246807b01b428c803d241204e403c817904e6047c4e3911f20da3b0a08fc179241201e428c803d027201b408f908d16be030a08fd20900f205e4036811f018607648db884502c90766036920900f205e408f80c31096059208fc11f23e6495c4d14179a41201e428c803d027201b40bc81d9035e09444c781dd131a0bc423f41dd83ba423406141dd83b206bc0bc920900f2146401e813900da0bdc0ee41d982f2482403c8519007a04e403690e701860bdc0ec914903bb01b4560898e83b301b40bc90e70186482403c8519007a04e40ee81d913450776904807921ce139c0614179a41201e4036886d1342271c0c89283073a0cdc06180f9099645244da833502f10766145923683671a249ef8c9f117e1084a6941a1808620c2094c2bf057a207a064c07d066e030c064835b025103260648925007a250c06480c303660cdc1ad81a0836700f414589c28343482403c811f290a1f7c3bf87810b521fa43d7920900f20bdc576866d0db21c64265803d115e245c918870b03420a2c003868b07860e6435a83c905b503264928337007a030c1ad8129019226741e189c3066a1e0a094caed0cda249436c8719241201e40ec81e703be22bc48b92310e160774003849f095e511c3bf87810b521fa489e84bb07324d041e6801f0742148a064d20900f2030c17b8aed0cda1c641ba87c30fd21ac42cf851f003d030e0948a0f01860d6c0948a0f0192219c03e40c393660324904807903d20bc40948a0f007a030c433828b138a0cd41b68471133d04a6064920900f200f406181e9036604a44d982f108fe2712094c0c92292032401e80c303d20a2c09441b38192219c0f48337068606444cf4129933e2d944e240c981922712067d0170c9d032643380c91416)))) (q (q (ReplayFast.packedGroup 6 0x964129825504ae2a3c0d4800f037a085c40841178396151c4a280aa82230034092841d0086002428891eb022206740558475128a067ca014111824a47ac01380250766003400480d10b864a2c18d92a30436094c0d78181022d03468f580d1022216d444841118a3a42bc448400d824a107401381c7040e15e409a8025001a04448f5851d215e224405280aa822300340128125008604d42bc802703e6081c05281c7052a1074088868109ca009c0e786e30cf6257452f901114ba098401c400d804e0a54843800d0d120442006d087004a003428e917e824b009c0928203227220b2092c04324aa46a400380090fa2046e06f87d282230024049802681cf096403840938de601242bc8203040e1bc436c86dd039e059c26b40719c5e093479b400ba46204648d582308013009c00480e70db2002c13282610e26127c8bf400b81ce1b64013809311761454003800b001201c4478811b077a005c08880d110d207cc53b917e82371b6428a846f0ae21bac9a385f729b242440bd885a81cf024c1238008801700240498571004e072c2ea825504b2023412340098ae2002484383c5077e002ca66801680cb3d341198df680b73a04789805b1e1500e60118a7721ed00260048027116200240738175299a05cc1da80270072097c00b81c710d242a44a8826514ed00e600480e7012600941da80270072146403281c7024a21a2032c0e702ea5334038806481cf00943728071004e05b420683dd002e095c07390991836310c37e8c5081cf0f7460e8c450dfa314a01cc11b0126002401286e5083601c4013812d0396175401c893901ce0522096c11b012600240128071004e00e40b68064807313cc27c83b5083600e40968949061d046e0498009004a0ed4038802702361b940968139002e071c434816c8273072c12b886902724264692843118a104e6693843118a504b62f68013024a089c032412587a61b940f989510d42127c53b9519039d046e01283b5083600e4013411182da253484c403989aa14442f686e5240a0344073830f00ee28fca6682070071039e25184730b760fe2004c09300e215c401386eb0bee420c84a9337105a174c305800900164a8401286e901ce18c41c982110599039e1ff851909aa4fac2908139035e03540734093852a009a038c4210ae2009c14a8636804f04ec013834b007a009c2b3800700e20094013813b022203a466f8cdd01263b22088c0270276306c60e8d75012705f462d4071800e009c3258fad01d236e2029c093247e022c9498c9b01a9009e09d80070e46053c0c0800300a62e4c47680e904e23a2c78f8fa904d2009c2af8f5300d333d4a0540538276001c0a7817d030205141ee8003036e04f409a812d022203fc07480271ec601a410581f91f32046c7a9804f00e2014c8568fa905721d448288fab0f9a16ec357812516463e8a034c13b000e053c3918621026a04b4001811101d206040a2813d02fa0f740db803d06aa0ecc591806920a205640fa8593024a15420accfa51ea62c744444069807a000c003814f02761c8c3108135025a04440748fa50aa602541aa8f630b9606040a283dd2aaa3ea42598a11082a3d4c400805f03ea1f949f6811b0c0206ac034414f9aea03a4764412d828a04ec09e812c828b007c0018145045e001c09d80e9183630746c9860f1ae9051600384650e4604ec0ac8d9908c600b40378169044648240a3411b8006044407f81450235053609a904082831b94820413b8816001a099c289051a0702098cb2d0de1014e7458f9500a63e62097c289051a0722096c097213e183c03c41238c5636d47ac85e51fd5047e2a985e6822b3dec1f38f78822336641178d9281f330bc28040f58e260bb411d40cf9d6e060474240c98a3a0fca061c8f711de06f2059cfa507c63e8a03cca97036e13e427984fd09fe05d40b99061032e27a403c820b0166030c0c5800d000e48cc0b4895904da03241b3828d03ae11440a340c98c323b4c5328222816702cc061c17f037502de111828d000d02ce54b84f909e613f427f818b084648ca03cca97036e21a40f1821d057e471a036c1a51205019e0558af2807f3e8c4268fb8807b0fd440b801e801b41c407a4007807a1b6403680c3019200fc03c800d295646ac00384bd00ce057c05988a5140202dc80b899d0fe2033c78c87e91c12113c4c68b8f132d033e01f8079021e033c18340b380ce00fc03c94ab019201b4061885f016e2102033c03f00f2043c0c2818b0f0a003607c806d01a200fc03c803d0db21454087801d00ce0c640598115001a05cca39887108ea0ee484f87530222005a08ac02303a6517a059c03d00da0344059406780da00f406880b3002a00fc03c810f235603e40d5806d02be033c06480c300ce01ec183831928be421c19a811505e6263405b89ae822b007c7ea83e51b4903e6036803f00f2034404040cf807e01e4096810f0266033c18c945e819f00f401f80790db2071c0e980c7826221a447780c7030d00fe064803d019e1c5c07c803f06f20ffa088c2b90de100fe01e80c9019e1c5c01f8147022a044400b4115828201b406180c9007a033c38b821f00ce0cd407c817105ee1b6428a9073106a231c19b9107000d044601e80c9019e1c5c01f81470222050403680c3043e019c19a80f902e20bdc36c81150dd2) (ReplayFast.packedGroup 6 0x2cb40e580af0052084c35f8211042a533c0d1830e805302b405781430bd600a424d8511042a0fe412086c3010e06f463b4029815e02b452f830f00fe00e2007c0af015a071c103800f069615e420e802907a222442f54029801e15e40b4820509ca07cc0e386a107f2128426a809305860ae409f8a7704ca09840b58a5d039e024200ec027003a071c052800f040a081c0248579005641ec014402b826a0f4c1e88869000a101444c4029801e05a42bc804903e6081c10281c70d420fe426a82310586042404985ed00520994130816b011a073c4894029807202f412c802c803b009c00b8429003a488c113401d804e2fe42fa80170396106ca6680a1003a128c25483d1113100760138bf9002e10a412b85f30836533412c825304aa17d4003801d0052145c25684ab09e203d46244029802e5334050825904a617d40e5802b005200b42a8820f24a2165495384a500c5007600e80a103960aec0178213026a00a42a89251274500a62a08028805f02840e586a1005a16ec0158215228900b60e584e507f216544489066805716ec2da802988e62262013c007050e0a5401383ff2412481426a93eb0a4206bc014802b17c6111c5fa402b87fe146490480290492088c0158447157e469c10c402b979e03ec562402988be114c5e88a5b04322ae48d381f0804f0f3c017802700621374460947d04f1009e0178029004e0f3c14a802b0cce4954016826504c2034c01b87f50f8a297411440318052009c14a854b006200d413080d308fa096c03e8228805f00a40138295005e00c401a82652542182c2038631194e0e4a01ac54b125a4d1c1e79055087249cc891862509f615c42b7947d0172136c13340318a960f3c48d86370ace15c41fa808506a21024058402f88ce117c01383cf0cce246c69c802b005a0d441328001273a08fc19a8b488057199c4a2851308721f4c27d80df246600dc3e8402984ae096482a4027879e144c0078205040e14b425090e2801b000400683e5004b03dc1c583a8801b003405d824f1f71003e10286bc801b384c71b82451c510026166820d040e1862002cba510e1000e0e386bf0b660adc3354001801200bc013800104b2191c00187d1000e099408d40038ace01c2000c02f000a000401381ff000636bc6c18db51b1a00d42b282570019000e01381ff000a000414a8257000e009400185d50ace17dc20680df1c9a003c73540258bc6037c7268e6b107a003e73286b31ca100368c28d6a800b0034000803d0ace00c400280170c6d003600680050002009c00187d10a6608d40148f79001e00947bd8115082a2d5c06740258fa6000c2af853303fe46143c4400f8052000c2af825d00d21e22006cf3700023cc46c18005004e00f4015804d1c9a09741088e9f1e56060402d400580a200140068009001e0094726400f80ca013c0068051000a00040048857004e001c00780d704a6095412c85651ca239847318e6b19ea076a032c04f001a01440028001004e001c00780d7015208440fd8e5110e6399a027c051000a0034004802514690036028800d000a00040048857004e095c12e827704c2182c23e8007009e08cc0328f792816159467a404f8152029c78488571e623c4c78583970b9a013c2c18873281628dc3ca87990f3608443b4879f0f9a1edc3aa850d044a0b541968f29011e01bc07387d7075e0bf4337938f0dd23ce2073c561074a3ce415d81031361023e1d590ad0ac23a0415d8f3880a3009c0288dcd04ba00140048de91bee013c0288dcd000238a42b2885704ee38bc2c1916e80e3005c9394051800a013606f8006801b0014000800910ae009c001866700a20f940388257001a0132038c0030cce01c4072855d0f9e1f641f2841308d2039a038c2570fa901363ea804d0cce000c12982591bee1e4c03840519c52093479840318002009c326803c805f000401e402581ae001a004c001001200f2007c00701ae095c7324009840e009a002cd5f000a364c0478a39000236bc01380070152081c0f982031b6236346d28581001e35ac13282611b6a36b42e682d50eda1e543cf87cd044a0024370400f804e001451c82071b6207cc6c68581000236bc2ab82031b4a357c00380a91b26023c0e18397005e41bc02887950f561f3439f800f1b6a098c0128da30dc242940768db7058635ba012c001001236ba007c7cd0f3e070c0008daf072e173456687d70542368c004c2b7057235bc84d8db6800b00146dc8c1d18360502002cd5f0002009c001815704a636340048db104b200140918db50f2a17243f5811e8013009c12682071b05001612b93e91ad5000601380090006001c00080051abe22cc1268d8303e6003a002c001004e002401280030cce07cc0028207000e003407282651c5638bc4b58a8a804b000401380070012000c129800f84b2095c0068d5f1b6a36343b28d6a801b037c0728dcc800300240138043024a0a5420e800d025a044400f8139022e00c401280ad030205f449c801704b2094c12a8257151e06a400780ab037a12b400081628063045c2888031012e094c12b8a8f015500c600387d100de1194018413b88ca118c0a34111822204e60b08125001a005a088c111025b009c003812d04ae35d406f8e44825b00242ad41118012049420e800d022e04440138295004a010c056817d002e)) (q (ReplayFast.packedGroup 6 0x7c320804b1a59002e36d86e711220b24158801103dd00260078aee80030024000800f00162f9c472400b8002003c00586dd0dca052a005c009000200340078083210a002c00b85670c6d002e0048001001e42146468017163e48cc02181208013003c00088e900074cfc617819320821b945ef4001801200040018401084e000400184010a2601043728a5f0012071c003800f148a1094024896e800700a400080090082071c0068007001e2914015800309f213cc27e929b02e605c40ba89cf028210942f6830d00be002c18f9087004a011c28e82a30b16232411b80748007010400480010056001c0078a450052071c00681870312049c16180450ae605b4075813502120af491180030046073c030805d00be147406488a7043900ae372881a8007071c00084eb0082003c37880770ae60af45d2891100062182014c1c70db20024007800100821c6406d86f10ae617b443c87150a2a001c0149365035605c4118816d056e04648998923143201dc5d28a45007a42ea014c6d90012003c00080410e32036c37885150052002400780410e32011c3be80090002003c0208719008e036c3e486d9004b13f40e3800f084a0c7c024908702f6031c1834001801201040068007001e00942b993b90bee49cc4df8a190ba6424400087150e3200ac52292a101362bbc0cc81bd01aa13740189378808f06f418f40018012001c0078a45004a00349dc89bf143215cc2fb909100022bbc0cc80410dd200c40bd8b170a9211e409980ef015230dc61d843f08be103c208872915922d74600832918050096004800d0002001c0078903004a011c04e8271165a014407280e91c2e3864316812702e209b41148e1080a300240078903008e09c400688ab07fe183483984af086d011e0048007001e2912004c00f000e0004004924d0c420034095810d01d2037c0624009826a014402086e5008e003c210841f00b2016c55581c701021ba445f800d0002001c032801f28d247ac1058009016e0d5c0ad846714d90026000838500110196000800708ca0d5c037895f1ae5016e0068007093204f4290813b003d0166000817d015604f4152801f045629ec1f28ce480a304d40238041038e0004003800f186a043402886e30cf601b42758b23007a007c07483e5007d014e0e38491057e016435280be80a31bc4028801f26b61b6402081c7001a15e444880fd01a2073a028c6f10db200341ee9265048e421a023c097210a003c023813500a1013e27a804e80a341cc84f804f82ba108a023c17d00f101060208be70082001c00780e3013a29e2020c00f008202d2015c04f005500f60e3803c8083071c006800f03aa230c31b84210bda02440238541003e00f62dd83f4801b0034029804100a202c404c803d001e493461a81b7193621a431081350a021b6c0ea8de5112101460298057001a003c01e81b7015a014409881d120e619ec29f882880a3014c006800f007a06dc02886f10aee19ec15f841711b6022202bc1690061014e007803d0105014627d80952621003601e800f11d206dc00686ef0de61b6c2bb811c801b00340b4850e801b00f400788e90062240c839872d000e04a45f58001004a240c522800d01d20394136801f1c22518c080403d801e17cc02b813500a62f7c3258051267e00f400593370a9d0146007946908560142029c5e90bde17cc396805b1a72014c48992930bd217bc84281ee80b71cb402b8007001e4cfc02d86ed165a0274522405b801e18ec02bc0570be6003c02d872d006200f600383f5007a0a2413a405b80ae17cc000800f00b64934018804b28d2007a02dc057038e016c47d8007001e02d407181e5013a2cb43924057838e015a02dc5410cf6066a023c0470001015e2f4864b0b5e01aa01ec3f5003e00f41f183e91b3500f61fa803d003d01461fa801f0002014402b83e51b3a08f46c3405797023eda028c3f5003e0f8c1f48b690001013e000801f21164ee40d6404d87c6152201ecd9d07ca3eda01ccfc108da3fca01ac5730baa4ee4051864100ad00c64168483227100be23a86e901e2316a016cc8d163e404437288e4805715cc9dc85f715ca01ca014c5d5143e06f4087854e804f06f4060400f804e00a4288801d001e100408992b50056005c05281d503a621a444c402b84b2095c21d400f801e007c0038465004e00a491f9209044601bc902801d089a0a1c5fa81d705ee00ac12a807d03221742015c027001e007c00b8207040608145f480011b52186c1f184211b4d00a6007801f000e11942318295028d009e0078027052a1612013d205001e007c003844d08b211941439209004e06bc014808b14b607c455c8bd113062d12014d209240a003c00f800708b211940f68be304462afc03794851695009e9049205206214940f68be304462d2c38c8a8d117100760e381cb002d003e013801d015a02bc0078017039600a4015802d07ea01fc434802f07e2126c84f402f804e00740078017039602bc014802d07ea01fc434802b015a2cb425483d1216213ac2488130805b02b40078017165a09640e580af04261fd412a8713005a0fcc83985ea805b13541378be6805712642518c0e8053009c00e800f002e072c05780ad084200a423a819f004500a6013801d001e005c0b4825704aa094c056842114f204c420e82592aaa) (q (ReplayFast.packedGroup 5 0x260078003026a001c34086f102c200040db8009243e136c85b8966801304d400380030d021bc400082090006003c09a8007036e0014394800902e230d4275820d03ee1b8c2dc84d709a24d6a004c0270011001e00780030106001c0018001261e001400781b7009e183c04080c0800f04d4003800b000a1b8c001800f11da015c00081b703ee075493388910c424d8a005c005000e1c5c3968003001e23b4000820d186a05540db86f12466404416182b90d1219ec005807f00f61384412800902e213ac06580530d4d00260de8af2800f000c00788ed186a00140008155036e085400386d90e321bc480882c305720024005c13f0186225a004c8ed03ee015413540078006003c4768001041200140e782150006003c4768001041a30d40aa80070012002c006801101ba2bcc0c0817d1066414423280130dc6014c9194013803e000c00780ff11da00041578033007e00c403f87bc8023000490481af23d628b2006cc0b03922d9c5b28af3035e2b4a005c0010006003c476820d186a00140aa80190dc60b0c919839d01ba014c2018066801300140e780010006003c476820d000e0a24146812f036a06e4010822300321a341619419073a0732002c00f01e6000e0008007001e00242a68003000a17541138013013a003407080d9275600e42b98209029a002c09a86e71122239c2bd85550a9e0adc087922507ba169440187f90ce2197470f82431f2d003600285d5044e02848398003001e00242a680010dca004409a81eb001900460c980f8801b02840fb81350069002e00280030012003c43786d30dce0532002c009001e02d40078009267e00040018073000e002c02b800500aa01fc0bb804d003d00160058009001e4cfc000803b0c82153437281f7143226fc002830f013e09fa005c00f00124cfc000803b0a9a002c00a801b0009002e372800f00124cfc2b98001007628644df854d000e002c02a807f285e05dc00892728017008c03b88691c85000e0008009001e08340014009a10a003c0038001001200742f980170842107c0058037026a082410685f5015a00341ee807f0216021c0118869174a00bc09b80630d060094144828d026604bc11c8e90804b3eec7cf8fcb1d1e2fbc019400d800200242f980170842003c106801f001a02cc008c01f0002001c232844d08c6051c9048a6902a20cd45aa400d800e000400485f305120804904815080170834251813d128e10e400f800b05120332005c4f909ee33941f18a748013000401b80b1001e00b400081f7026a00c4095857319360024104820d030200dc69c8869078e495448d800f001648cc252813d0e0e) (ReplayFast.packedGroup 3 0x3001e001c474800503aa0002002c003001e001c08389028003003c00181b7000e240c00286f1165a00044748009145622441e8800b013a41cc48286db041a2e641ff400b80020024001800f000e240c00286f1165a28ac474820d0172206c01840058012000c0078007120623a48398005169a00041068155036e1b8c161823110e206c428e8a3f084e2c848354009800e000c00788e9169a00040aa81b702a601ec4384007800a0004007800302aa06dc09a800700122c345ee88ed0d821aec04b83ad213d002609a800700062b0c00781b70002083434086f102c20024188810501b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35130 : (runProg 6 (evenMask 217) (s35130,get4 s35130 0) p35130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h40 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7802 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),(R Z4891 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1918 109),Z5857,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2809 u23 23),Z6964,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u84 Z181 84),Z4096,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1198 87),(R Z5247 u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2195,(R Z6274 u16 16),Z2195,Z2195⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7193 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4562,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5677,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6530 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3238,(R Z7389 u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z708 78),(R Z4744 u72 72),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1661,Z5765,Z1661,Z1661⟩,⟨(R u49 Z2579 49),Z6781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R Z7603 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,(R Z4991 u93 93),Z1042,Z1042⟩,⟨Z1988,Z6002,Z1988,Z1988⟩,⟨(R u87 Z2831 87),(R Z6992 u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4232,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,Z5268,Z1273,Z1273⟩,⟨(R u107 Z2230 107),(R Z6346 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R Z7299 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4596,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u84 Z1457 84),Z5701,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R Z2483 u104 104) u110 110),(R Z6587 u94 94),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,⟨Z3298,Z7426,Z3298,Z3298⟩⟩,⟨⟨Z772,(R Z4783 u72 72),Z772,Z772⟩,⟨Z1731,Z5787,Z1731,Z1731⟩,⟨(R Z2650 u20 20),(R Z6828 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3527,(R Z7652 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1108 22),Z5012,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u40 Z2050 40),Z6062,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2868,(R Z7056 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R Z324 u23 23),Z4490,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1349 90),Z5289,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2247 43),(R Z6414 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3090,(R Z7330 u16 16),Z3090,Z3090⟩⟩,⟨⟨Z565,Z4632,Z565,Z565⟩,⟨Z1579,(R Z5722 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2512 113),Z6646,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,Z7469,Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4854 u72 72) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z5808,Z1779,Z1779⟩,⟨(R u84 Z2673 84),(R Z6868 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3614,(R Z7681 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1182 87),Z5032,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u40 Z2066 40),Z6206,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u113 Z2921 113),(R Z7128 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u40 Z363 40),(R Z4533 u93 93),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1399,(R Z5658 u93 93),Z1399,Z1399⟩,⟨Z2294,Z6462,Z2294,Z2294⟩,⟨(R u109 Z3145 109),(R Z7355 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z614,Z4696,Z614,Z614⟩,⟨(R Z1621 u93 93),(R Z5743 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2530 49),Z6724,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,Z7568,Z3385,Z3385⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z4872 u72 72),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u40 Z1844 40),Z5831,(R u40 Z1844 40),(R u40 Z1844 40)⟩,⟨Z2731,(R Z6928 u16 16),Z2731,Z2731⟩,⟨Z3716,(R Z7771 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7812,(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),(R Z4897 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1931 109),Z5867,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2815,Z6969,Z2815,Z2815⟩⟩,⟨⟨(R Z189 u72 72),Z4106,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1215 22),Z5252,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R Z2204 u110 110),(R (R Z6292 u16 16) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7226 u64 64),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4569,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1445,Z5683,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6542,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3246,Z7398,Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4748 u72 72),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1671,Z5770,Z1671,Z1671⟩,⟨(R u113 Z2603 113),Z6789,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1096 22),Z4996,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1994 u110 110),(R Z6026 u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2840,(R Z7002 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u22 Z263 22),Z4240,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1279 u26 26),Z5274,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2235 107),Z6362,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,(R Z7308 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z531 43),Z4602,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,(R Z5709 u93 93),Z1471,Z1471⟩,⟨(R u49 Z2491 49),(R Z6594 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u126 Z3302 126),(R Z7435 u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z776,(R Z4841 u72 72),Z776,Z776⟩,⟨Z1753,Z5792,Z1753,Z1753⟩,⟨(R Z2654 u20 20),Z6843,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3553,(R Z7657 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4005 u72 72) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1112 22),Z5017,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u40 Z2054 40),Z6072,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2875,(R Z7064 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z341,Z4498,Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),Z5299,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2251 43),Z6422,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3101,(R (R Z7334 u16 16) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z588 u16 16),Z4654,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,(R Z5727 u93 93),Z1588,Z1588⟩,⟨(R u113 Z2516 113),(R Z6686 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,(R Z7485 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z5815,Z1784,Z1784⟩,⟨(R u49 Z2682 49),Z6889,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R Z7686 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z148,(R Z4040 u72 72),Z148,Z148⟩,⟨(R u87 Z1186 87),Z5038,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 Z2072 40),(R Z6234 u16 16),(R u40 Z2072 40),(R u40 Z2072 40)⟩,⟨(R u113 Z2937 113),(R Z7141 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4537 u93 93),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1410,Z5663,Z1410,Z1410⟩,⟨(R u45 Z2307 45),Z6476,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3195 126),(R (R Z7363 u16 16) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨Z1630,(R Z5749 u93 93),Z1630,Z1630⟩,⟨(R u113 Z2550 113),Z6736,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,Z7573,Z3413,Z3413⟩⟩,⟨⟨(R u84 Z971 84),(R Z4877 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1856 40),Z5838,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u126 Z2762 126),(R Z6937 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3739,(R Z7778 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1033 84),(R Z4926 u93 93),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u40 Z1954 40),Z5974,(R u40 Z1954 40),(R u40 Z1954 40)⟩,⟨(R u87 Z2820 87),Z6974,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1226 u20 20) u23 23),Z5257,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R u43 Z2218 43),Z6304,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3011 43),(R Z7256 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z498 78),Z4574,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1449,Z5689,Z1449,Z1449⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3262,Z7413,Z3262,Z3262⟩⟩,⟨⟨(R Z747 u16 16),(R Z4774 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u94 94),Z5775,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2613 113),Z6808,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,Z7628,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1100 22),Z5001,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u40 Z2006 40),Z6046,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u40 Z2846 40),(R Z7007 u94 94),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4470 u93 93),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1306 u93 93),Z5280,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2239 107),Z6386,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3074 u64 64),(R Z7320 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4608,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1490,(R Z5713 u93 93),Z1490,Z1490⟩,⟨(R u49 Z2499 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u126 Z3306 126),(R Z7454 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z810,(R Z4845 u72 72),Z810,Z810⟩,⟨Z1768,Z5797,Z1768,Z1768⟩,⟨Z2662,(R Z6851 u94 94),Z2662,Z2662⟩,⟨Z3578,Z7663,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1120 22),Z5023,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R u40 Z2058 40),(R Z6134 u94 94),(R u40 Z2058 40),(R u40 Z2058 40)⟩,⟨(R Z2887 u104 104),(R Z7086 u94 94),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4516 u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1361,Z5306,Z1361,Z1361⟩,⟨(R u107 Z2271 107),Z6442,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,(R Z7339 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z596,Z4672,Z596,Z596⟩,⟨Z1605,(R Z5732 u93 93),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(R Z6708 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,Z7501,Z3352,Z3352⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4863 u72 72),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u107 Z1818 107),Z5820,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z6900 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3637,(R Z7726 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4048 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1190 87),Z5044,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6246 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7164,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4542 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1419,Z5667,Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6486,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7368 u16 16) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4726,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5756,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6766 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3427,(R Z7588 u94 94),Z3427,Z3427⟩⟩,⟨⟨Z982,(R Z4882 u72 72),Z982,Z982⟩,⟨(R Z1884 u104 104),Z5843,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2772,Z6942,Z2772,Z2772⟩,⟨Z3760,(R Z7788 u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1038 84),Z4931,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,⟨Z2827,Z6979,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z227 65),Z4216,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1245 84),(R Z5262 u93 93),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u107 Z2226 107),Z6318,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),(R Z7294 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4586,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5695,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2435,(R Z6574 u94 94),Z2435,Z2435⟩,⟨(R u126 Z3293 126),Z7419,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z752,(R Z4778 u72 72),Z752,Z752⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5780,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2633,(R Z6820 u94 94),Z2633,Z2633⟩,⟨Z3503,(R Z7643 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1104 22),(R Z5007 u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z2044 u104 104),Z6054,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2853,(R Z7021 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z309,Z4480,Z309,Z309⟩,⟨(R u90 Z1342 90),Z5285,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2243 43),Z6404,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3078 u64 64),(R Z7325 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,(R Z5718 u93 93),Z1573,Z1573⟩,⟨(R u113 Z2508 113),Z6620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3310,(R Z7459 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4850 u72 72) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1772,Z5802,Z1772,Z1772⟩,⟨(R u84 Z2669 84),(R (R Z6855 u64 64) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1178 87),Z5028,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u40 Z2062 40),Z6182,(R u40 Z2062 40),(R u40 Z2062 40)⟩,⟨(R Z2891 u104 104),Z7108,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z356,(R Z4520 u93 93),Z356,Z356⟩,⟨Z1384,(R Z5654 u93 93),Z1384,Z1384⟩,⟨(R u107 Z2275 107),Z6454,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7344 u16 16) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z609,Z4684,Z609,Z609⟩,⟨(R u87 Z1615 87),(R Z5737 u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2526 49),Z6718,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,(R Z7536 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4868 u72 72),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1830 107),Z5825,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),(R Z6917 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3691,(R (R Z7740 u64 64) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4080 u93 93),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1194 87),Z5050,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,(R (R Z6258 u16 16) u94 94),Z2175,Z2175⟩,⟨(R u126 Z2978 126),(R Z7176 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨(R (R Z1434 u20 20) u26 26),Z5673,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 Z2324 109),(R Z6498 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),(R Z7374 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4740 u72 72) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1657,Z5761,Z1657,Z1657⟩,⟨(R u113 Z2558 113),(R Z6775 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,(R Z7598 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4886 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1888 u104 104),Z5851,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2787,Z6959,Z2787,Z2787⟩,⟨Z3765,(R (R Z7793 u64 64) u94 94),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,Z7808,(R u1 Z4 1)⟩,⟨(R u84 Z1026 84),(R Z4893 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1924 109),Z5859,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2810 u23 23),Z6966,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z182,Z4102,Z182,Z182⟩,⟨(R u87 Z1199 87),Z5248,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2201,(R Z6278 u16 16),Z2201,Z2201⟩,⟨(R u90 Z2987 90),Z7215,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4564,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5679,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2330 45),(R Z6534 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,(R (R Z7391 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R Z4745 u72 72),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1668,Z5767,Z1668,Z1668⟩,⟨(R u49 Z2588 49),(R Z6784 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R (R Z7604 u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1050 22),Z4993,(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R (R Z1990 u104 104) u110 110),Z6010,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u87 Z2832 87),Z6997,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4234,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1275 u26 26),Z5269,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2232 107),(R Z6348 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),(R Z7303 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4598,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1458,Z5702,Z1458,Z1458⟩,⟨(R Z2484 u110 110),(R Z6588 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3299,Z7429,Z3299,Z3299⟩⟩,⟨⟨Z773,(R (R Z4838 u72 72) u93 93),Z773,Z773⟩,⟨Z1742,Z5789,Z1742,Z1742⟩,⟨(R Z2651 u20 20),(R Z6830 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3545,(R Z7653 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3984 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1109 22),Z5013,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u40 Z2051 40),(R Z6066 u94 94),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2870,(R Z7058 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z325 u23 23),Z4492,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1353 90),Z5291,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2248 43),(R Z6416 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3091,(R (R Z7331 u16 16) u64 64),Z3091,Z3091⟩⟩,⟨⟨Z568,Z4640,Z568,Z568⟩,⟨Z1582,(R Z5724 u93 93),Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R Z6650 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,(R Z7473 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4855 u72 72) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z5810,Z1780,Z1780⟩,⟨(R u84 Z2674 84),(R Z6877 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3616,Z7682,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4034 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1183 87),Z5033,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u40 Z2067 40),Z6214,(R u40 Z2067 40),(R u40 Z2067 40)⟩,⟨(R u113 Z2924 113),(R Z7137 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z365,(R Z4534 u93 93),Z365,Z365⟩,⟨Z1407,(R Z5659 u93 93),Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6464,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3185 126),(R Z7358 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z615,Z4700,Z615,Z615⟩,⟨Z1625,(R Z5744 u93 93),Z1625,Z1625⟩,⟨(R u49 Z2531 49),Z6727,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3388,(R Z7569 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z4873 u72 72),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u40 Z1849 40),Z5832,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2734,Z6933,Z2734,Z2734⟩,⟨Z3719,(R Z7772 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7814 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),(R Z4898 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1939,Z5870,Z1939,Z1939⟩,⟨(R u87 Z2817 87),(R Z6970 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z194,Z4107,Z194,Z194⟩,⟨(R u22 Z1216 22),Z5253,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2206 u110 110),Z6298,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2999,(R Z7229 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z492 78),Z4570,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1446,Z5686,Z1446,Z1446⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6550,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3258,(R Z7402 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z4750 u72 72),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1672 u94 94),Z5771,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2604 113),(R Z6792 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,Z7623,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1097 22),Z4997,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R (R Z1995 u104 104) u110 110),(R Z6040 u16 16),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2841,(R Z7004 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z269 u14 14),Z4242,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1283 90),Z5276,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2236 107),(R Z6366 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3067,(R (R Z7311 u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨Z533,Z4603,Z533,Z533⟩,⟨Z1472,(R Z5710 u93 93),Z1472,Z1472⟩,⟨(R u49 Z2492 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u126 Z3303 126),(R Z7444 u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4842 u72 72),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1754,Z5793,Z1754,Z1754⟩,⟨Z2659,Z6844,Z2659,Z2659⟩,⟨Z3555,(R Z7658 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4006 u72 72) u93 93),Z88,Z88⟩,⟨(R u22 Z1113 22),Z5018,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u40 Z2055 40),Z6086,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2877,Z7069,Z2877,Z2877⟩⟩,⟨⟨(R u87 Z342 87),Z4500,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5300,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2252 43),Z6430,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3102,(R Z7335 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z589,Z4656,Z589,Z589⟩,⟨Z1591,(R Z5728 u93 93),Z1591,Z1591⟩,⟨(R u113 Z2517 113),(R Z6688 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,Z7489,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z5817,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),Z6891,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3632,(R Z7687 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,(R Z4045 u72 72),Z152,Z152⟩,⟨(R u87 Z1187 87),Z5039,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u40 Z2075 40),(R Z6236 u16 16),(R u40 Z2075 40),(R u40 Z2075 40)⟩,⟨Z2942,(R Z7142 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z406,(R Z4538 u93 93),Z406,Z406⟩,⟨Z1411,Z5664,Z1411,Z1411⟩,⟨(R u45 Z2308 45),Z6478,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7365 u16 16) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4717,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1636,Z5753,Z1636,Z1636⟩,⟨(R u113 Z2551 113),(R Z6739 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,Z7574,Z3417,Z3417⟩⟩,⟨⟨(R u84 Z972 84),(R Z4878 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1867,Z5839,Z1867,Z1867⟩,⟨Z2763,Z6938,Z2763,Z2763⟩,⟨Z3756,(R Z7779 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1034 84),Z4927,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u40 Z1955 40),Z5978,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2821,Z6975,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z5258 u93 93),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u43 Z2221 43),Z6312,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R Z7261 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z499 90),Z4576,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5692,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R Z7414 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z748 u16 16),(R Z4775 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1676,Z5776,Z1676,Z1676⟩,⟨(R u113 Z2614 113),(R Z6809 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,(R Z7629 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1101 22),(R Z5003 u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2035,Z6050,Z2035,Z2035⟩,⟨Z2847,(R (R Z7008 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z300,(R Z4472 u93 93),Z300,Z300⟩,⟨(R u90 Z1335 90),Z5281,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2240 107),Z6394,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3075 u64 64),(R Z7321 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4610,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1492,(R Z5714 u93 93),Z1492,Z1492⟩,⟨(R u49 Z2505 49),Z6612,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3307,(R Z7456 u94 94),Z3307,Z3307⟩⟩,⟨⟨Z813,(R Z4846 u72 72),Z813,Z813⟩,⟨Z1769,Z5798,Z1769,Z1769⟩,⟨(R u84 Z2663 84),(R Z6852 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3581,Z7664,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1175 87),Z5024,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 Z2059 40),(R Z6136 u94 94),(R u40 Z2059 40),(R u40 Z2059 40)⟩,⟨Z2888,Z7095,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z346 87),(R Z4517 u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1362,Z5307,Z1362,Z1362⟩,⟨(R u107 Z2272 107),(R Z6446 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3117 45),(R Z7340 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z602,Z4676,Z602,Z602⟩,⟨(R u87 Z1606 87),(R Z5733 u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2523 49),(R Z6710 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,(R Z7503 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z4864 u72 72),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u107 Z1819 107),Z5822,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),Z6904,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,(R Z7733 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4056,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1191 87),Z5046,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7166 u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4544 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,Z5668,Z1420,Z1420⟩,⟨(R u109 Z2321 109),(R Z6490 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4728,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5757,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6767 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,Z7593,Z3432,Z3432⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4883 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1885 u104 104),Z5844,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u126 Z2774 126),Z6943,(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z3762,(R (R Z7790 u64 64) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1039 84),Z4932,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1975,(R Z5994 u94 94),Z1975,Z1975⟩,⟨(R u87 Z2828 87),Z6980,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4218,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,(R Z5263 u93 93),Z1254,Z1254⟩,⟨(R u107 Z2227 107),Z6320,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),(R Z7295 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u90 Z505 90),Z4588,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5697,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6582 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3294 126),Z7420,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z756,(R Z4779 u72 72),Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5782,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2639,Z6822,Z2639,Z2639⟩,⟨Z3505,Z7645,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1105 22),(R Z5008 u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R Z2046 u104 104),Z6055,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u40 Z2856 40),(R Z7030 u64 64),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z315,Z4485,Z315,Z315⟩,⟨(R u90 Z1343 90),Z5286,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2244 43),Z6406,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3079,(R Z7327 u16 16),Z3079,Z3079⟩⟩,⟨⟨(R u107 Z557 107),Z4624,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,(R Z5719 u93 93),Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R Z6628 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3315,(R (R Z7460 u64 64) u94 94),Z3315,Z3315⟩⟩,⟨⟨Z822,(R (R Z4851 u72 72) u93 93),Z822,Z822⟩,⟨Z1774,Z5803,Z1774,Z1774⟩,⟨(R u84 Z2670 84),Z6856,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3591,(R Z7672 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1179 87),Z5029,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u40 Z2063 40),Z6186,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R Z2892 u104 104),(R Z7109 u94 94),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4525 u93 93),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1385,(R Z5655 u93 93),Z1385,Z1385⟩,⟨(R u107 Z2276 107),Z6456,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7350 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z610,Z4690,Z610,Z610⟩,⟨(R u87 Z1616 87),(R Z5738 u93 93),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2527 49),Z6719,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R (R Z7538 u64 64) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4869 u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1833,Z5827,Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R Z6919 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3694,(R Z7753 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4084,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1195 87),Z5051,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2176,(R (R Z6260 u16 16) u94 94),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7179 u16 16) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z463,Z4556,Z463,Z463⟩,⟨(R (R Z1435 u20 20) u26 26),Z5674,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 Z2325 109),Z6514,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4741 u72 72),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1658,Z5762,Z1658,Z1658⟩,⟨Z2575,(R Z6777 u16 16),Z2575,Z2575⟩,⟨Z3439,(R Z7600 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4888 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1889 u104 104),Z5853,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2789,Z6961,Z2789,Z2789⟩,⟨Z3767,(R (R Z7795 u64 64) u94 94),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,Z7809,(R u1 Z8 1)⟩,⟨(R u84 Z1027 84),(R Z4894 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1925 109),Z5863,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2811 u23 23),Z6967,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u84 Z183 84),Z4104,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1200 87),Z5249,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2202 u110 110),(R Z6280 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z2989 126),(R Z7218 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4566,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),Z5681,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2331 45),(R Z6536 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3241,(R Z7392 u16 16),Z3241,Z3241⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4746 u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1669,Z5768,Z1669,Z1669⟩,⟨(R u49 Z2591 49),Z6786,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,Z7608,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1068 u23 23),Z4994,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1991 u104 104) u110 110),Z6014,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R u87 Z2833 87),(R Z7000 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z244,Z4236,Z244,Z244⟩,⟨(R Z1276 u26 26),Z5272,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2233 107),Z6350,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R (R Z7306 u16 16) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4600,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u84 Z1459 84),Z5704,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z6590 u94 94),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3300,Z7430,Z3300,Z3300⟩⟩,⟨⟨Z774,(R Z4839 u72 72),Z774,Z774⟩,⟨Z1745,Z5790,Z1745,Z1745⟩,⟨(R Z2652 u20 20),(R Z6839 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3547,(R Z7655 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1110 22),Z5015,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u40 Z2052 40),(R Z6068 u94 94),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2871,(R (R Z7059 u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z326 u23 23),Z4494,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5294,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2249 43),Z6418,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3099,(R Z7332 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z579,Z4650,Z579,Z579⟩,⟨Z1584,(R Z5725 u93 93),Z1584,Z1584⟩,⟨(R u113 Z2514 113),Z6674,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R Z7482 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4856 u72 72) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,Z5811,Z1781,Z1781⟩,⟨Z2675,Z6886,Z2675,Z2675⟩,⟨Z3618,Z7683,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,(R Z4036 u72 72),Z139,Z139⟩,⟨(R u87 Z1184 87),Z5035,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u40 Z2068 40),Z6218,(R u40 Z2068 40),(R u40 Z2068 40)⟩,⟨(R u113 Z2928 113),(R Z7138 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4535 u93 93),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,(R Z5660 u93 93),Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z6466,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3186 126),(R Z7360 u16 16),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z616,Z4706,Z616,Z616⟩,⟨Z1626,(R Z5746 u93 93),Z1626,Z1626⟩,⟨(R u49 Z2532 49),(R Z6730 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3390,Z7570,Z3390,Z3390⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z4875 u72 72),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u40 Z1850 40),Z5834,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u22 Z2750 22),Z6934,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3722,(R (R Z7775 u64 64) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,Z7843,(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),(R Z4900 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨Z2818,Z6972,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z195 1),Z4108,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1217 22),Z5254,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2213 43),Z6300,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3005 43),Z7234,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z496 78),Z4571,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1447 84),Z5687,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6554,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3260,(R Z7410 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z724,(R Z4772 u72 72),Z724,Z724⟩,⟨(R Z1673 u94 94),Z5773,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2605 113),(R Z6797 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,(R Z7626 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1098 22),Z4998,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1996,Z6042,Z1996,Z1996⟩,⟨(R u40 Z2843 40),(R Z7005 u94 94),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u78 Z282 78),Z4244,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1284 90),Z5278,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3072,(R Z7316 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R u107 Z542 107),Z4604,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R Z5711 u93 93),Z1477,Z1477⟩,⟨(R u49 Z2495 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u126 Z3304 126),Z7449,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4843 u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1755,Z5795,Z1755,Z1755⟩,⟨Z2660,(R Z6848 u94 94),Z2660,Z2660⟩,⟨Z3572,(R (R Z7659 u64 64) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4008 u72 72) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),Z5021,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u40 Z2056 40),(R Z6098 u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2879,(R Z7073 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u87 Z343 87),Z4512,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5303,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2269 107),Z6434,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3103,(R Z7336 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R Z590 u16 16),Z4664,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1603 87),(R Z5729 u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2518 113),Z6690,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R Z7492 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4861 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1807,Z5818,Z1807,Z1807⟩,⟨(R u49 Z2694 49),(R Z6892 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3633,(R Z7701 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z154,(R Z4046 u72 72),Z154,Z154⟩,⟨(R u87 Z1188 87),Z5042,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6242 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R (R Z7144 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),(R Z4539 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5665,Z1412,Z1412⟩,⟨(R u45 Z2311 45),Z6480,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7366 u16 16) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4718,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1646 u16 16),Z5754,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2552 113),(R Z6747 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,Z7576,Z3418,Z3418⟩⟩,⟨⟨(R u87 Z979 87),(R Z4879 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1878,Z5840,Z1878,Z1878⟩,⟨(R u126 Z2768 126),Z6939,(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z3758,(R (R Z7781 u64 64) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1036 84),Z4928,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u40 Z1956 40),Z5982,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R u87 Z2822 87),Z6977,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z225 65),Z4208,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z5259 u93 93),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u43 Z2224 43),(R Z6314 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),(R (R Z7264 u64 64) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4578,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1451 90),Z5693,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6570 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3291 126),Z7415,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4776 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1677 u94 94),Z5778,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2626,Z6814,Z2626,Z2626⟩,⟨Z3500,(R Z7634 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1102 22),(R Z5004 u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨(R u40 Z2850 40),Z7012,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z302,Z4476,Z302,Z302⟩,⟨(R u90 Z1337 90),Z5282,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2241 107),(R Z6398 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3076,(R Z7322 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z551 107),Z4612,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u22 Z1521 22),(R Z5716 u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2506 113),Z6614,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3308,(R Z7457 u94 94),Z3308,Z3308⟩⟩,⟨⟨(R u78 Z815 78),(R Z4848 u72 72),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1770,Z5799,Z1770,Z1770⟩,⟨(R u84 Z2664 84),(R Z6853 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3582,(R Z7666 u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4018 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1176 87),Z5025,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 Z2060 40),Z6140,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R Z2889 u104 104),(R Z7098 u94 94),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4518 u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1365,Z5309,Z1365,Z1365⟩,⟨(R u107 Z2273 107),(R Z6448 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3119 45),(R Z7341 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z603,Z4680,Z603,Z603⟩,⟨(R u87 Z1607 87),(R Z5734 u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2524 49),(R Z6712 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7531 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4865 u72 72),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u107 Z1827 107),Z5823,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),Z6905,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,(R Z7734 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4074,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1192 87),Z5047,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6254 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7172 u64 64),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4550 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1423,Z5669,Z1423,Z1423⟩,⟨(R u109 Z2322 109),(R Z6492 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z7372 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4734 u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5758,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,(R Z7596 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4884 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1886 u104 104),Z5847,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u126 Z2777 126),(R Z6945 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩,⟨Z3763,(R Z7791 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1040 84),Z4933,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1976,(R Z5996 u94 94),Z1976,Z1976⟩,⟨(R u87 Z2829 87),(R Z6981 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4220,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,(R Z5264 u93 93),Z1266,Z1266⟩,⟨(R u107 Z2228 107),Z6334,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z7297 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z512,Z4592,Z512,Z512⟩,⟨(R u90 Z1455 90),Z5698,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2480,(R Z6585 u94 94),Z2480,Z2480⟩,⟨Z3295,(R Z7422 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z758,(R Z4780 u72 72),Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5783,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2642,Z6824,Z2642,Z2642⟩,⟨Z3506,Z7648,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1106 22),(R Z5009 u93 93),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z2047 u104 104),Z6056,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u40 Z2859 40),(R Z7033 u64 64),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z321 u23 23),Z4487,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u90 Z1347 90),Z5287,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2245 43),Z6410,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3082,(R Z7328 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R u107 Z558 107),Z4626,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,(R Z5720 u93 93),Z1576,Z1576⟩,⟨(R u113 Z2510 113),Z6634,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z7464,Z3317,Z3317⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4852 u72 72) u93 93),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1775,Z5804,Z1775,Z1775⟩,⟨Z2671,Z6858,Z2671,Z2671⟩,⟨Z3595,Z7678,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1180 87),Z5030,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u40 Z2064 40),(R Z6198 u94 94),(R u40 Z2064 40),(R u40 Z2064 40)⟩,⟨(R u49 Z2902 49),Z7114,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z359,(R Z4526 u93 93),Z359,Z359⟩,⟨Z1397,(R Z5656 u93 93),Z1397,Z1397⟩,⟨(R u107 Z2277 107),(R Z6458 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7353 u16 16) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z612,Z4692,Z612,Z612⟩,⟨Z1617,(R Z5739 u93 93),Z1617,Z1617⟩,⟨(R u49 Z2528 49),Z6721,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z7545 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4870 u72 72),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1837,Z5828,Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R Z6920 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3707,(R Z7762 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z176,Z4086,Z176,Z176⟩,⟨(R u87 Z1196 87),Z5053,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2177,(R Z6264 u16 16),Z2177,Z2177⟩,⟨(R u126 Z2983 126),(R Z7184 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4558,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5675,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u109 Z2326 109),Z6518,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3236 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4742 u72 72),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,Z5763,Z1659,Z1659⟩,⟨(R u49 Z2576 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7601 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4889 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1890,Z5854,Z1890,Z1890⟩,⟨Z2792,(R Z6962 u94 94),Z2792,Z2792⟩,⟨Z3773,(R (R Z7796 u64 64) u94 94),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R Z7811 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),(R Z4895 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 Z1930 109),Z5865,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2812 u23 23),Z6968,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u84 Z187 84),Z4105,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1201,Z5250,Z1201,Z1201⟩,⟨(R Z2203 u110 110),(R Z6282 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7223,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u90 Z488 90),Z4568,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1444 84),Z5682,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2334 45),Z6540,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3242,(R (R Z7396 u16 16) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4747 u72 72),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1670,Z5769,Z1670,Z1670⟩,⟨(R u113 Z2602 113),Z6788,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R Z7611 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4995,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R (R Z1993 u104 104) u110 110),Z6022,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨Z2834,(R Z7001 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u22 Z250 22),Z4238,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1278 u26 26),Z5273,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2234 107),Z6354,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3047,(R Z7307 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z530 43),Z4601,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1467,(R Z5708 u93 93),Z1467,Z1467⟩,⟨(R u49 Z2490 49),(R Z6592 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u126 Z3301 126),(R Z7433 u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z775,(R Z4840 u72 72),Z775,Z775⟩,⟨Z1749,Z5791,Z1749,Z1749⟩,⟨(R Z2653 u20 20),Z6841,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3550,(R Z7656 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4004 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1111 22),Z5016,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u40 Z2053 40),Z6070,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2873,(R Z7063 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z340 87),Z4496,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5298,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2250 43),Z6420,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3100,(R Z7333 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R Z587 u16 16),Z4652,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1585,(R Z5726 u93 93),Z1585,Z1585⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,Z7483,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4858 u72 72) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5813,Z1782,Z1782⟩,⟨Z2681,Z6888,Z2681,Z2681⟩,⟨Z3619,(R Z7684 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,(R Z4038 u72 72),Z141,Z141⟩,⟨(R u87 Z1185 87),Z5037,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u40 Z2069 40),(R Z6230 u64 64),(R u40 Z2069 40),(R u40 Z2069 40)⟩,⟨(R u113 Z2934 113),(R Z7140 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u40 Z369 40),(R Z4536 u93 93),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1409,(R Z5662 u93 93),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6474,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3189 126),(R (R Z7362 u16 16) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z617,Z4708,Z617,Z617⟩,⟨Z1627,(R Z5747 u93 93),Z1627,Z1627⟩,⟨(R u113 Z2549 113),(R Z6732 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,Z7571,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z970 84),(R Z4876 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1853,Z5836,Z1853,Z1853⟩,⟨(R Z2755 u62 62),Z6936,(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3735,(R Z7777 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R Z7847 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1032 84),(R Z4902 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u40 Z1944 40),(R Z5966 u16 16),(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨Z2819,(R Z6973 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z200 1),Z4112,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1221,Z5255,Z1221,Z1221⟩,⟨(R u43 Z2214 43),Z6302,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3009 43),(R Z7237 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4572,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1448 84),Z5688,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6562,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3261,Z7411,Z3261,Z3261⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4773 u72 72) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u94 94),Z5774,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2612 113),Z6806,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,Z7627,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1099 22),Z4999,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u40 Z2003 40),Z6044,(R u40 Z2003 40),(R u40 Z2003 40)⟩,⟨Z2844,(R Z7006 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z291 78),Z4252,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1290 90),Z5279,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2238 107),Z6382,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3073 u64 64),(R (R Z7319 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4606,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1489,(R Z5712 u93 93),Z1489,Z1489⟩,⟨(R u49 Z2496 49),(R (R Z6599 u64 64) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u126 Z3305 126),(R Z7453 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4844 u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1756,Z5796,Z1756,Z1756⟩,⟨(R u84 Z2661 84),(R Z6849 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3575,Z7662,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4010 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1115 22),Z5022,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u40 Z2057 40),Z6118,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2881,Z7078,Z2881,Z2881⟩⟩,⟨⟨Z344,(R Z4514 u93 93),Z344,Z344⟩,⟨Z1360,Z5304,Z1360,Z1360⟩,⟨(R u107 Z2270 107),Z6438,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3104,(R Z7338 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z592,Z4669,Z592,Z592⟩,⟨Z1604,(R Z5731 u93 93),Z1604,Z1604⟩,⟨(R u113 Z2520 113),(R Z6698 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,(R Z7500 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z883,(R Z4862 u72 72),Z883,Z883⟩,⟨(R u107 Z1815 107),Z5819,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),Z6897,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,(R (R Z7704 u64 64) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,(R Z4047 u72 72),Z159,Z159⟩,⟨(R u87 Z1189 87),Z5043,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,(R Z7151 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z434 65),(R Z4540 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5666,Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6482,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7367 u16 16) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4720,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1647 u64 64),Z5755,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2553 113),(R Z6755 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3420,(R Z7577 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u87 Z980 87),(R Z4880 u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1879,Z5842,Z1879,Z1879⟩,⟨(R u126 Z2771 126),Z6941,(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3759,(R Z7787 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1037 84),Z4929,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u40 Z1959 40),Z5984,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u87 Z2823 87),Z6978,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4212 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1236 87),(R Z5260 u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2225 43),(R Z6316 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3031 107),(R Z7271 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z503 78),Z4580,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1452 90),Z5694,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6572 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3292 126),Z7418,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z750,(R Z4777 u72 72),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5779,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R Z6817 u64 64),Z2628,Z2628⟩,⟨Z3501,(R Z7642 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1103 22),(R Z5006 u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z2043 u104 104),Z6053,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u40 Z2852 40),Z7018,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z305,Z4478,Z305,Z305⟩,⟨(R u90 Z1341 90),Z5284,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨(R Z3077 u64 64),(R (R Z7323 u16 16) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4618,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R Z5717 u93 93),Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3309,(R Z7458 u94 94),Z3309,Z3309⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4849 u72 72) u93 93),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1771,Z5801,Z1771,Z1771⟩,⟨Z2665,(R Z6854 u94 94),Z2665,Z2665⟩,⟨Z3585,Z7668,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1177 87),Z5026,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u40 Z2061 40),Z6178,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R Z2890 u104 104),Z7103,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z354,(R Z4519 u93 93),Z354,Z354⟩,⟨Z1383,(R Z5653 u93 93),Z1383,Z1383⟩,⟨(R u107 Z2274 107),Z6450,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3121 45),(R (R Z7342 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z608,Z4682,Z608,Z608⟩,⟨Z1608,(R Z5735 u93 93),Z1608,Z1608⟩,⟨(R u49 Z2525 49),Z6713,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z7535 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z4867 u72 72),Z936,Z936⟩,⟨(R u107 Z1828 107),Z5824,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R Z6908 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3644,(R Z7737 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4076,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z1193 87),Z5048,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R Z6256 u16 16),Z2155,Z2155⟩,⟨(R u126 Z2973 126),(R Z7175 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z455,(R Z4552 u93 93),Z455,Z455⟩,⟨Z1432,Z5671,Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R Z7373 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4739 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5760,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6772 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,(R Z7597 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4885 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1887,Z5849,Z1887,Z1887⟩,⟨(R Z2783 u86 86),(R Z6950 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3764,(R Z7792 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1041 84),Z4936,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1979,Z6000,Z1979,Z1979⟩,⟨Z2830,(R Z6991 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z233 65),Z4228,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5267 u93 93),Z1267,Z1267⟩,⟨(R u107 Z2229 107),Z6336,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4594,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u84 Z1456 84),Z5699,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z6586 u94 94),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3297,(R Z7425 u94 94),Z3297,Z3297⟩⟩,⟨⟨Z767,(R Z4781 u72 72),Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5785,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2645,Z6825,Z2645,Z2645⟩,⟨Z3519,(R Z7651 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1107 22),(R Z5011 u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2048,Z6058,Z2048,Z2048⟩,⟨Z2867,(R Z7036 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u23 23),Z4488,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1348 90),Z5288,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2246 43),Z6412,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3089,(R Z7329 u16 16),Z3089,Z3089⟩⟩,⟨⟨Z559,Z4628,Z559,Z559⟩,⟨Z1578,(R Z5721 u93 93),Z1578,Z1578⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z7467 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4853 u72 72) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z5807,Z1778,Z1778⟩,⟨(R u84 Z2672 84),(R Z6862 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3613,Z7679,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1181 87),Z5031,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u40 Z2065 40),Z6204,(R u40 Z2065 40),(R u40 Z2065 40)⟩,⟨(R u49 Z2908 49),(R Z7117 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4528 u93 93),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1398,(R Z5657 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2278 107),(R Z6460 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3143 109),(R Z7354 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z613,Z4694,Z613,Z613⟩,⟨(R u87 Z1618 87),(R Z5742 u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2529 49),(R Z6722 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R Z7560 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z960 u20 20),(R Z4871 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1843 40),Z5829,(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨(R u113 Z2726 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3708,(R Z7768 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4088,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1197 87),Z5055,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2178,(R Z6266 u16 16),Z2178,Z2178⟩,⟨(R u126 Z2984 126),Z7189,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z483 u26 26),Z4560,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),Z5676,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2327 109),Z6526,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3237,(R Z7388 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z702 78),(R Z4743 u72 72),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1660,Z5764,Z1660,Z1660⟩,⟨(R u49 Z2578 49),Z6780,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,(R Z7602 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4890 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u45 Z1892 45),Z5856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2795,Z6963,Z2795,Z2795⟩,⟨Z3774,Z7798,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35130 ok35130)
