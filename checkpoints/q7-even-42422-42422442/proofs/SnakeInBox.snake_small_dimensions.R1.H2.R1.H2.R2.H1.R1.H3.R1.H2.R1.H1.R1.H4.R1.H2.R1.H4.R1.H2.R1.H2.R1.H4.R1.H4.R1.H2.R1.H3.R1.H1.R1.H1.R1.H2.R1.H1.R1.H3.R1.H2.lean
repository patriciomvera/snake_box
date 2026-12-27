import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436585663037532) (lf 57349) (lf 57349)) (node (lf 1279072873453092876) (lf 112159850332176) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 864792845495992472) (lf 102266661453876) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 974871) (lf 765703206855852070) (lf 974871) (lf 974871))) (node (node (lf 84122371432581) (lf 3375389) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128487) (lf 8265096191712208519192) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 8707664933691781955620) (lf 16980386013) (lf 16980386013))) (node (node (lf 927820697673220230) (lf 3342661) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 130303739125901) (lf 94569274638376) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 1044951123436044330) (lf 114912455614601) (lf 114912455614601)) (lf 16040911047)) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170901) (lf 116560312827956) (lf 12148170901) (lf 12148170901)) (node (lf 8781650092566125297862) (lf 7231916387398939181068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007157))) (node (node (node (lf 2483101701) (lf 17114783935) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104910) (lf 8264898033328603856920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12550824107) (lf 116560312827956) (lf 12550824107) (lf 12550824107)) (node (lf 5973385289) (lf 1044928582776586282) (lf 5973385289) (lf 5973385289))) (node (node (lf 1006739467) (lf 3309861) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 6641602572536254922782) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581233) (lf 138552156323916) (lf 1581233) (lf 1581233)) (node (lf 1585320401457315920) (lf 9002803834970951778346) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10035389090457605750796) (lf 3490133) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369129474381381648) (lf 9297969753449839362088) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 5302231115) (lf 1044923083607834632) (lf 5302231115) (lf 5302231115)) (lf 7449976939)) (node (node (lf 3691192343) (lf 9371630615761105649680) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930803) (lf 112162668904506) (lf 34638441930803) (lf 34638441930803)) (node (lf 12396576851988690042896) (lf 738678309751390228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1135041812513980628))) (node (node (node (lf 13221666949) (lf 3227907) (lf 13221666949) (lf 13221666949)) (node (lf 1008911880453079184) (lf 116558433779736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565599989932) (lf 113261912113206) (lf 105565599989932) (lf 105565599989932)) (node (lf 1007709) (lf 1071954578587369522) (lf 1007709) (lf 1007709))) (node (node (lf 1140957195) (lf 3277107) (lf 1140957195) (lf 1140957195)) (node (lf 128104984289417) (lf 7084360459103108497438) (lf 128104984289417) (lf 128104984289417)) (node (lf 125908377247941) (lf 950352989259120652) (lf 125908377247941) (lf 125908377247941)) (node (lf 133056612319460) (lf 8560118009296671146032) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 114909770817677) (lf 3539297) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289668611578937106450) (lf 9298059825442386935848) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 114912724082829) (lf 6272559594774731063308) (lf 114912724082829) (lf 114912724082829)) (lf 68726792233005)) (node (node (lf 31337759301641) (lf 6641602564839673528336) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008921229322158224) (lf 9002749779680795328532) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1144050111280365750))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1324114368224616454) (lf 9371765728147973521432) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 69823216672799) (lf 8265060181606887161914) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 1099005863165591656) (lf 1728667) (lf 1728667))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 9371783745845017919518) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 116010423418930) (lf 1646665) (lf 1646665)) (lf 16443613413)) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864371) (lf 98967589650476) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898083468) (lf 1062937482385784844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1648378493627318350)) (node (node (lf 7969822186296669536392) (lf 7379508356586416799760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639449) (lf 139654889193596) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 8707691946493453205524) (lf 134705007206549) (lf 134705007206549)) (lf 17114833147)))) (node (node (node (node (lf 155659) (lf 2072821) (lf 155659) (lf 155659)) (node (lf 156136825323532) (lf 139647641436176) (lf 156136825323532) (lf 156136825323532)) (node (lf 1531963) (lf 7527172400960118521908) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 882796797167697958) (lf 1777863) (lf 1777863))) (node (node (lf 110511187370117) (lf 3490077) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061861) (lf 9298167903037351002136) (lf 31339370061861) (lf 31339370061861)) (node (lf 1441187619047669808) (lf 112163608428616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 8560118002699601379364) (lf 794719) (lf 794719))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906181) (lf 950367285326413872) (lf 128107668906181) (lf 128107668906181)) (lf 1908841)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622757) (lf 139650057355316) (lf 12416622757) (lf 12416622757)) (node (lf 1712209) (lf 8707664920497642422284) (lf 1712209) (lf 1712209)) (lf 8389566549))) (node (node (node (lf 4630618117) (lf 17114833089) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 6715389545532692463640) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845856939) (lf 138550545711156) (lf 16845856939) (lf 16845856939)) (node (lf 794713) (lf 828759099197292592) (lf 794713) (lf 794713))) (node (node (lf 5033287691) (lf 3227943) (lf 5033287691) (lf 5033287691)) (node (lf 128104984289447) (lf 98966650126366) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953526433) (lf 138552290541646) (lf 12953526433) (lf 12953526433)) (node (lf 15101206689) (lf 7231952432688632627242) (lf 15101206689) (lf 15101206689))) (node (node (lf 97316511015053) (lf 3490135) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 7379517376979811090472) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893197963) (lf 6493992579054663139336) (lf 13893197963) (lf 13893197963)) (lf 16846266603)) (node (node (lf 3691241495) (lf 6715326490739862650896) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 1523770) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 801728704534691860) (lf 123709085573325) (lf 123709085573325)) (lf 9298262528114529304756))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 10773348927599370633253) (lf 139648178307096) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 138550948823212) (lf 9371900852629469298742) (lf 138550948823212) (lf 138550948823212)) (node (lf 679963) (lf 936849888300892216) (lf 679963) (lf 679963))) (node (node (lf 5167521805) (lf 3424565) (lf 5167521805) (lf 5167521805)) (node (lf 8560081976655523119240) (lf 98966650126366) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026932878649892996) (lf 950349691261059092) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258181) (lf 9002947953457562779696) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559497) (lf 3178857) (lf 114910844559497) (lf 114910844559497)) (node (lf 102816619602099) (lf 8265096200508301541416) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724033677) (lf 8707529812508821061644) (lf 114912724033677) (lf 114912724033677)) (lf 13429788191944442740780)) (node (node (lf 10330573028832560988180) (lf 94567664025616) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 6789167512429386874900) (lf 1745107) (lf 1745107)) (lf 1693418338862825528))) (node (node (node (lf 40134926016521) (lf 3326223) (lf 40134926016521) (lf 40134926016521)) (node (lf 100066833784966) (lf 102264782405656) (lf 100066833784966) (lf 100066833784966)) (node (lf 106115691405471) (lf 8265096210403906191418) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 109961766567966) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 134154579869812) (lf 44535120437257) (lf 44535120437257)) (lf 16443547813)) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 9371783753541599313964) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 6567779557548658819084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131407344877774)) (node (node (lf 253979) (lf 7527091316375616405520) (lf 253979) (lf 253979)) (node (lf 94298575369917379513745432) (lf 7527091336166825705524) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9003002018649834406036) (lf 747687708834709540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816755)))) (node (node (node (node (lf 1204357) (lf 16980549853) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399822) (lf 6715326495137909162008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11585104751532957909034) (lf 109963242962996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2023635) (lf 1071947981517602854) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 3440927) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999397) (lf 6641584558137745408030) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575585) (lf 9371900862525073948744) (lf 12953575585) (lf 12953575585)) (node (lf 1843423) (lf 9003074047650059616292) (lf 1843423) (lf 1843423))) (node (node (lf 44531361898505) (lf 3440975) (lf 44531361898505) (lf 44531361898505)) (node (lf 130303739076749) (lf 6715425583125804515368) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 720657313366704136) (lf 128107668906121) (lf 128107668906121)) (lf 128108608430249)) (node (node (lf 954862087250813074) (lf 5829855753602429288464) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702591025317) (lf 112162400469046) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412361) (lf 7674728317161321299980) (lf 53331750412361) (lf 53331750412361)) (lf 68727329169461))) (node (node (node (lf 9463472261) (lf 17047716032) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 8264916047727113371672) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980123835) (lf 8264979114614571089974) (lf 16980123835) (lf 16980123835)) (node (lf 729113) (lf 1044931881311469616) (lf 729113) (lf 729113))) (node (node (lf 13624254603) (lf 3244331) (lf 13624254603) (lf 13624254603)) (node (lf 101716705222821) (lf 112160789856286) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953940561512800755716) (lf 138552693194836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 942183) (lf 9003056036550084984874) (lf 942183) (lf 942183))) (node (node (lf 114908697059465) (lf 3490139) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318323159184) (lf 9371765736944066543656) (lf 97318323159184) (lf 97318323159184)) (node (lf 59928820162629) (lf 6789149491433807593480) (lf 59928820162629) (lf 59928820162629)) (lf 16040943819)) (node (node (lf 10268893319) (lf 92368640737296) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 123158187999296) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573265) (lf 1044923084413141012) (lf 123709085573265) (lf 123709085573265)) (lf 974951))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 810742502202318980) (lf 7822230218754297856024) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 35738356244511) (lf 138550679928886) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 936853186835775550) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3408183) (lf 95117487743115) (lf 95117487743115)) (node (lf 1342130966965346314) (lf 100066161770526) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5302198343) (lf 116009483894820) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 9002839868166017318962) (lf 7315693605) (lf 7315693605))) (node (node (lf 7674638247921714299016) (lf 3178861) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213631667) (lf 139649252048936) (lf 133603213631667) (lf 133603213631667)) (node (lf 121509793800333) (lf 765699906978791436) (lf 121509793800333) (lf 121509793800333)) (lf 139104127393965)) (node (node (lf 84122774184073) (lf 112159850332176) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 1736788) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 9002776801278559600660) (lf 64327672045637) (lf 64327672045637)) (lf 2056315))) (node (node (node (lf 79791760605864921497911300) (lf 3178773) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 126456052375686) (lf 7600959361861928157208) (lf 126456052375686) (lf 126456052375686)) (node (lf 140200686117023) (lf 9371954898024021098554) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 8707628904894762926116) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365067) (lf 3506497) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 1098994318561935396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7986815079)) (node (node (lf 3556974613) (lf 3473785) (lf 3556974613) (lf 3556974613)) (node (lf 11363446580124630417428) (lf 123156845821996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 114912858300559) (lf 6494019602851450667020) (lf 114912858300559) (lf 114912858300559)) (lf 1990771)) (node (node (lf 10671579283) (lf 102264245534736) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719529) (lf 100067638165556) (lf 106115288719529) (lf 106115288719529)) (node (lf 778329) (lf 828752502127525924) (lf 778329) (lf 778329)) (lf 16846250171)))) (node (node (node (node (lf 80273610948740) (lf 14093884496544902398014) (lf 80273610948740) (lf 80273610948740)) (node (lf 105014166282383) (lf 6641584554839210524696) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325107) (lf 112162266251316) (lf 12819325107) (lf 12819325107)) (node (lf 2023575) (lf 828755800662409258) (lf 2023575) (lf 2023575))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 8264898036627138740254) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953526449) (lf 113263388508236) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 6567833617236861780010) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398541) (lf 3293521) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605737) (lf 7527082322370501181480) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560262138234951729288) (lf 792721504474628104) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1049465172316979368)) (node (node (lf 1237015) (lf 6641512492847125954576) (lf 1237015) (lf 1237015)) (node (lf 16443154581) (lf 138550679928886) (lf 16443154581) (lf 16443154581)) (node (lf 44535388905489) (lf 792721504877281294) (lf 44535388905489) (lf 44535388905489)) (lf 134706483601589))) (node (node (node (lf 10000375941) (lf 16913268928) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454609) (lf 102264782405656) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953493677) (lf 9371810780636921724982) (lf 12953493677) (lf 12953493677)) (node (lf 15101272265) (lf 882803394237464626) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476885643) (lf 3211569) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160357) (lf 1294366) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 9372081019704308629600) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 8707664940288851722288) (lf 1990885) (lf 1990885))) (node (node (lf 88520417976457) (lf 3440993) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 9297996775047603634216) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 8560117987306438590472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610)) (node (node (lf 10671546503) (lf 8264898028930557345808) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 112163608428616) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 6493992585651732906004) (lf 123709085524113) (lf 123709085524113)) (lf 16577880247))) (node (node (node (lf 11208351879) (lf 3326217) (lf 11208351879) (lf 11208351879)) (node (lf 1026919682631049348) (lf 9371756720948718764056) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 69823350956063) (lf 8265006138411358617658) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 1098986071956291652) (lf 2056413) (lf 2056413))) (node (node (lf 112709673787525) (lf 3277113) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578930204810) (lf 7600896314765679738910) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13490512007) (lf 116009886548010) (lf 13490512007) (lf 13490512007)) (lf 15906709733)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322962) (lf 1409068) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8117504253868195217548) (lf 855771899526365196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298226494919463764140)) (node (node (lf 101715631349897) (lf 138548129792016) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825655833) (lf 138553498501216) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 9002803822876323872788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615675))) (node (node (node (lf 84122371432583) (lf 3408153) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 7822338305145354944536) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551833759) (lf 9371846814931498893376) (lf 140200551833759) (lf 140200551833759)) (node (lf 761933) (lf 8560081973902582349860) (lf 761933) (lf 761933))) (node (node (lf 113810124972175) (lf 3195205) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 9371954882630858309662) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 950360687853895722) (lf 114912455614661) (lf 114912455614661)) (lf 16040927463)) (node (node (lf 5704425477) (lf 3219847) (lf 5704425477) (lf 5704425477)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405532717255) (lf 8707628891700623392780) (lf 131405532717255) (lf 131405532717255)) (lf 16443662515)) (node (node (lf 12550627467) (lf 9371810759746200797200) (lf 12550627467) (lf 12550627467)) (node (lf 106115288703129) (lf 7379535397975390371892) (lf 106115288703129) (lf 106115288703129)) (node (lf 679959) (lf 1044925284241702948) (lf 679959) (lf 679959)) (lf 68727329366109))))) (node (node (node (node (node (lf 155653) (lf 2072827) (lf 155653) (lf 155653)) (node (lf 156136825372692) (lf 113259361976336) (lf 156136825372692) (lf 156136825372692)) (node (lf 833265998702641304) (lf 9297996781644673400884) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038938879508502) (lf 792724804620124198) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 92918464454789) (lf 3391773) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833174537) (lf 116558433779736) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356228145) (lf 9371954901322555981888) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 9002812838871671652388) (lf 14832804045) (lf 14832804045))) (node (node (lf 927828394321764490) (lf 3424585) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 1062965521945559082) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015)) (node (node (lf 117110136283283) (lf 3506557) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154611) (lf 123157382692916) (lf 16443154611) (lf 16443154611)) (node (lf 8191291231262545068174) (lf 8707655913298387664908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566579))) (node (node (node (lf 4630585349) (lf 17114718399) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843072142) (lf 92369177608216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12550824091) (lf 9298113875234985246772) (lf 12550824091) (lf 12550824091)) (node (lf 729173) (lf 1062942981286101034) (lf 729173) (lf 729173))) (node (node (lf 1812045835) (lf 3326245) (lf 1812045835) (lf 1812045835)) (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 1581217) (lf 139651667968076) (lf 1581217) (lf 1581217)) (node (lf 15101304993) (lf 6789203553321033809962) (lf 15101304993) (lf 15101304993))) (node (node (lf 10035389090457605750792) (lf 3539285) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 9371756729744811786280) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13893214411) (lf 1062937482117349384) (lf 13893214411) (lf 13893214411)) (lf 7315742763)) (node (node (lf 2080563219) (lf 6198817656675055681552) (lf 2080563219) (lf 2080563219)) (node (lf 31339772796967) (lf 113262180548666) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632502259728) (lf 747685509006147604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1135041812513980596))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 1008911880453030032) (lf 123155503644696) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1135012671697354924) (lf 8265096208204882935862) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 761883) (lf 1098976176351641650) (lf 761883) (lf 761883))) (node (node (lf 3020005387) (lf 3309875) (lf 3020005387) (lf 3020005387)) (node (lf 128105521160329) (lf 7379508364282998194206) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111747289221) (lf 950352989393338382) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 8707691961886615994416) (lf 1876069) (lf 1876069))) (node (node (lf 114910844559501) (lf 3228003) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289920815357227335731) (lf 7822338313941447966760) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 112713566560397) (lf 6493920523659648335884) (lf 112713566560397) (lf 112713566560397)) (lf 13429788191944845590604)) (node (node (lf 31337759285257) (lf 6715389541134645952528) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008921229187940496) (lf 9002758786880050085908) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7852597305))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 10847144912192706764806) (lf 7084387477402337886232) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11732696719620923932726) (lf 112162668904506) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1663131) (lf 1099008062188847212) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401546) (lf 3162431) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416811) (lf 105563719991326) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 122607493185586) (lf 40136939708425) (lf 40136939708425)) (lf 15906676933)) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 7527091331768779194412) (lf 29140480991253) (lf 29140480991253)) (node (lf 1695823) (lf 1098966279404814348) (lf 1695823) (lf 1695823)) (lf 140203773485263)) (node (node (lf 7969822190145161576584) (lf 98965710602256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362543145) (lf 6863008549512073887796) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 9002839851673342902292) (lf 134704470204565) (lf 134704470204565)) (lf 16980599027)))) (node (node (node (node (lf 1161938600137375748) (lf 2072813) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 7600959377255090946100) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 936839992696242214) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3522845) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (node (lf 175926222979120) (lf 9371864833728054919240) (lf 175926222979120) (lf 175926222979120)) (node (lf 778319) (lf 8707691955289546227748) (lf 778319) (lf 778319))) (node (node (lf 9346855575561) (lf 3490125) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577741) (lf 123156577386536) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 1098994319367241776) (lf 128106595131529) (lf 128106595131529)) (lf 7047274569)) (node (node (lf 117110136283269) (lf 3408255) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622741) (lf 102266795671606) (lf 12416622741) (lf 12416622741)) (node (lf 44535523156041) (lf 7674674273965792755724) (lf 44535523156041) (lf 44535523156041)) (lf 8389566517))) (node (node (node (lf 2483200005) (lf 17114603713) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 6862963498122637312024) (lf 123705863954585) (lf 123705863954585)) (node (lf 9224227823600260169882) (lf 139650057355316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 855780696961564720) (lf 6510288921) (lf 6510288921))) (node (node (lf 9597722763) (lf 3260711) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 100066161770526) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 8707691958588081111082) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114908697059469) (lf 3539287) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751733905) (lf 8264961092519480180776) (lf 106114751733905) (lf 106114751733905)) (node (lf 1053955576194228362) (lf 6789140484234552836104) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 15906726091)) (node (node (lf 3691175943) (lf 86871082516496) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407855638) (lf 138550948364346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 828750302298963988) (lf 114912858316945) (lf 114912858316945)) (lf 1135041811574325428))) (node (node (node (lf 2617368583) (lf 3326211) (lf 2617368583) (lf 2617368583)) (node (lf 10773348923201055662084) (lf 6715425574329711493144) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 138551351476396) (lf 123157516910646) (lf 138551351476396) (lf 138551351476396)) (node (lf 1007691) (lf 1044936279357980728) (lf 1007691) (lf 1007691))) (node (node (lf 42334217707533) (lf 3506485) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118009301034123400) (lf 9297969747952281223198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026937276696404100) (lf 950352989795991572) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258149) (lf 9003056039848619868208) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844690577) (lf 3211625) (lf 114910844690577) (lf 114910844690577)) (node (lf 133602945179827) (lf 116559507521576) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960662733) (lf 9002677717688710758412) (lf 130306960662733) (lf 130306960662733)) (lf 139104127639757)) (node (node (lf 84628054252196339615170568) (lf 98965710602256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 1687630) (lf 1515577) (lf 1515577)) (node (lf 1990867) (lf 7231889370199221420052) (lf 1990867) (lf 1990867)) (lf 1693418338862694456))) (node (node (node (lf 40134926082057) (lf 3408145) (lf 40134926082057) (lf 40134926082057)) (node (lf 126456052383911) (lf 9297996766251510611992) (lf 126456052383911) (lf 126456052383911)) (node (lf 140200686117051) (lf 9298113878533520130106) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 6494019616045590200356) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3375425) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055082509) (lf 9371846796239801221150) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 134155385176180) (lf 48933166948361) (lf 48933166948361)) (lf 15369543845)) (node (node (lf 1677893651) (lf 3408249) (lf 1677893651) (lf 1677893651)) (node (lf 64325255864357) (lf 7527172396562072010796) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 6789140486433576091660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139654017663182)) (node (node (lf 221195) (lf 100065222246416) (lf 221195) (lf 221195)) (node (lf 106115288719541) (lf 7600878312461798129716) (lf 106115288719541) (lf 106115288719541)) (node (lf 9002984002601856041108) (lf 765702107344224292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816747)))) (node (node (node (node (lf 1138823) (lf 16980484317) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777367054) (lf 86871619387416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11585104751532957909018) (lf 9298059832039456702516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728663) (lf 1098969579281874982) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 3473695) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112224777) (lf 6715371534432717832222) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581247) (lf 123158724870216) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 6789194543922755797030) (lf 1827023) (lf 1827023))) (node (node (lf 44533509398543) (lf 3457359) (lf 44533509398543) (lf 44533509398543)) (node (lf 15906218125) (lf 6862999535715749363752) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443769540) (lf 738678308946083848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108474212521)) (node (node (lf 7822230218758660702340) (lf 6198790635077291409424) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 116560447045686) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535523123217) (lf 738678309348737038) (lf 44535523123217) (lf 44535523123217)) (lf 112434676543674628493180980))) (node (node (node (lf 10000343173) (lf 139654889996480) (lf 10000343173) (lf 10000343173)) (node (lf 106113677861009) (lf 94568200896536) (lf 106113677861009) (lf 106113677861009)) (node (lf 12550840493) (lf 102266795671606) (lf 12550840493) (lf 12550840493)) (node (lf 15101272277) (lf 1062946279820984368) (lf 15101272277) (lf 15101272277))) (node (node (lf 10403045515) (lf 3260715) (lf 10403045515) (lf 10403045515)) (node (lf 97318121808009) (lf 113260301500446) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266820) (lf 139652204838996) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1594336947366314084) (lf 9003074050948594499626) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 97317584773263) (lf 3318163) (lf 97317584773263) (lf 97317584773263)) (node (lf 105564995944592) (lf 7084387486198430908456) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388872717) (lf 8560036922513145774088) (lf 44535388872717) (lf 44535388872717)) (lf 16040943787)) (node (node (lf 12282175639) (lf 6641584550441164013584) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 1572928) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 1062937482922655764) (lf 123709085556937) (lf 123709085556937)) (lf 974903))) (node (node (node (lf 11208302727) (lf 3211529) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631073957) (lf 8264952076524132401176) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 69823350956091) (lf 139650191573046) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 1062953976402378814) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 102266125508746) (lf 9297978755151535980574) (lf 102266125508746) (lf 102266125508746)) (node (lf 6912811079) (lf 122606553661476) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 8707718987882426777656) (lf 7852564549) (lf 7852564549))) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 837769598330101906) (lf 98967589650476) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 130305886822541) (lf 792721504743063564) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930598604)) (node (node (lf 88520954912905) (lf 116557896908816) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558553) (lf 138552693194836) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 6567833605142233874452) (lf 64327135043605) (lf 64327135043605)) (lf 8523849851))) (node (node (node (lf 79791760605869319544422404) (lf 3277077) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 7822320290746845429784) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 138550948364346) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 9002776810074652622884) (lf 8389369941) (lf 8389369941))) (node (node (lf 113809185431691) (lf 3522881) (lf 113809185431691) (lf 113809185431691)) (node (lf 11068532859376786292772) (lf 113260301500446) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99135164195684672269221896) (lf 950352991003951142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047274567)) (node (node (lf 5704458261) (lf 3506553) (lf 5704458261) (lf 5704458261)) (node (lf 11363716797751741530132) (lf 139649520484396) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 131405666967751) (lf 6567806579146423091212) (lf 131405666967751) (lf 131405666967751)) (lf 7852679219)) (node (node (lf 10671579275) (lf 9297996761853464100880) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719513) (lf 9297978767246163886132) (lf 106115288719513) (lf 106115288719513)) (node (lf 729159) (lf 855774099891798052) (lf 729159) (lf 729159)) (lf 9372081034555501134010)))) (node (node (node (node (lf 1089541) (lf 14093884494345342271550) (lf 1089541) (lf 1089541)) (node (lf 105014032031887) (lf 7379454317788934766616) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325099) (lf 9298077846437966217268) (lf 12819325099) (lf 12819325099)) (node (lf 9076798002143725928598) (lf 855777398426681386) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379454317793767399558) (lf 3195173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728185999369) (lf 92369580261406) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953526433) (lf 116561923440716) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738600517712) (lf 6789194546121779052586) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398537) (lf 3375445) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 7822230227550390878248) (lf 35737416605713) (lf 35737416605713)) (node (lf 8560262142083443769480) (lf 801728703729385480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1049465172316979368)) (node (node (lf 1677910035) (lf 7822104113566684741648) (lf 1677910035) (lf 1677910035)) (node (lf 134702322458773) (lf 139650191573046) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 801728704132038670) (lf 53331750395921) (lf 53331750395921)) (lf 139104664461525))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745617040) (lf 105563317338136) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 16980123829) (lf 109963377180726) (lf 16980123829) (lf 16980123829)) (node (lf 15101272217) (lf 936846589766008882) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624500363) (lf 3162419) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 138549069316126) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 139654889193596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 9002812845468741419056) (lf 1925351) (lf 1925351))) (node (node (lf 97316510998665) (lf 3473761) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284441139) (lf 9371783751342576058408) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939107644646129676) (lf 720654015100207116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1941613)) (node (node (lf 12282224791) (lf 92368640737296) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 116561655005256) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322191048) (lf 6567779561946705330196) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783975))) (node (node (node (lf 13355835527) (lf 3178765) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 9298023806540972556346) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 1044949473497514064) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 3359035) (lf 112711552868493) (lf 112711552868493)) (node (lf 128655344099466) (lf 8264979101420431556638) (lf 128655344099466) (lf 128655344099466)) (node (lf 15503843527) (lf 122606956314666) (lf 15503843527) (lf 15503843527)) (lf 16443580645)) (node (node (lf 3422724115) (lf 3342703) (lf 3422724115) (lf 3422724115)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 882793497290637324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135037413527748780)) (node (node (lf 6789122479188201341064) (lf 139647641436176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 139653010145376) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974708232082422267924) (lf 6789203541226405904404) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523833451))) (node (node (node (lf 92918464454791) (lf 3424537) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 9371864829330008408128) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1024093) (lf 8707655926492527198244) (lf 1024093) (lf 1024093))) (node (node (lf 113810124955787) (lf 3227973) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739125925) (lf 138549069316126) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 950363986388828202) (lf 128106595147973) (lf 128106595147973)) (lf 16577798375)) (node (node (lf 5704687637) (lf 3375485) (lf 5704687637) (lf 5704687637)) (node (lf 101716973740181) (lf 109963242962996) (lf 101716973740181) (lf 101716973740181)) (node (lf 113813078204559) (lf 9002776796880513089548) (lf 113813078204559) (lf 113813078204559)) (lf 16577880243)) (node (node (lf 837756402512576650) (lf 7822320286348798918672) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101716973658265) (lf 7527109350565335220276) (lf 101716973658265) (lf 101716973658265)) (node (lf 778263) (lf 1062939682751217700) (lf 778263) (lf 778263)) (lf 1711436586065756268))))) (node (node (node (node (node (lf 90119) (lf 16980599029) (lf 90119) (lf 90119)) (node (lf 156136825372684) (lf 123154966773776) (lf 156136825372684) (lf 156136825372684)) (node (lf 864792845495894168) (lf 9371783757939645825076) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777875) (lf 801732003874881574) (lf 1777875) (lf 1777875))) (node (node (lf 110510650499205) (lf 3440925) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 9298113859841822457880) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223028280) (lf 9372081002112122585152) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 7010591500505180471332) (lf 16980353237) (lf 16980353237))) (node (node (lf 927828394321764486) (lf 3457353) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390243469) (lf 100066832859176) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 1071972721200316458) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927)) (node (node (lf 99516071190661) (lf 3539325) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 1474612) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092566125297806) (lf 9002803818478277361676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679221))) (node (node (node (lf 1409392645) (lf 9408965512754617893054) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845856947) (lf 123157382692916) (lf 16845856947) (lf 16845856947)) (node (lf 5973385241) (lf 1098971778305130538) (lf 5973385241) (lf 5973385241))) (node (node (lf 2885787659) (lf 3162407) (lf 2885787659) (lf 2885787659)) (node (lf 101716705222823) (lf 94568603549726) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115288670369) (lf 9372081008709192351820) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272273) (lf 8707664936990316838954) (lf 15101272273) (lf 15101272273))) (node (node (lf 79724190736521) (lf 3359063) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766697) (lf 6863008542915004121128) (lf 106114751766697) (lf 106114751766697)) (node (lf 15772262603) (lf 1098966279136378888) (lf 15772262603) (lf 15772262603)) (lf 7181262891)) (node (node (lf 3691175955) (lf 86871082516496) (lf 3691175955) (lf 3691175955)) (node (lf 65424767508531) (lf 116560715481146) (lf 65424767508531) (lf 65424767508531)) (node (lf 12396644407632368042000) (lf 765699907515662356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1135041812513849524))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 1245208) (lf 1351717) (lf 1351717)) (node (lf 138551351525556) (lf 116560447045686) (lf 138551351525556) (lf 138551351525556)) (node (lf 680011) (lf 855785095008075832) (lf 680011) (lf 680011))) (node (node (lf 5167489035) (lf 3326259) (lf 5167489035) (lf 5167489035)) (node (lf 6789194545579406164104) (lf 7527082316872943042590) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026937276964864197) (lf 116009215361044) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315726437) (lf 9002839867066505691184) (lf 7315726437) (lf 7315726437))) (node (node (lf 97317584773257) (lf 3309923) (lf 97317584773257) (lf 97317584773257)) (node (lf 11289920813158069854226) (lf 112161460944936) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130305886871693) (lf 6567707499954620760076) (lf 130305886871693) (lf 130305886871693)) (lf 13429788191944845590572)) (node (node (lf 10330428896601853558792) (lf 7379472327789397770256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076626847213796245654) (lf 1671244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 6494019607249497178132) (lf 1728595) (lf 1728595)) (lf 7852466233))) (node (node (node (lf 22541666230281) (lf 3211535) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 7527109335172172431384) (lf 100616656707719) (lf 100616656707719)) (node (lf 11732696719070832541726) (lf 9371864826031473524794) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 2056347) (lf 6494001601647080685604) (lf 2056347) (lf 2056347))) (node (node (lf 918828891447050372) (lf 3244351) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 24741897609229) (lf 9298023791147809767454) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 101165807853624) (lf 57729259986953) (lf 57729259986953)) (lf 15906676901)) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 100067101294636) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806735) (lf 6272631652368769122316) (lf 61028331806735) (lf 61028331806735)) (lf 140203773452495)) (node (node (lf 7969822190145161560200) (lf 9297969740255699828752) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362543129) (lf 7084369478396991160372) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406084) (lf 9002866873271107174420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980599019)))) (node (node (node (node (lf 1106053) (lf 2072797) (lf 1106053) (lf 1106053)) (node (lf 10551960965571011592206) (lf 86871619387416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 67624193450035) (lf 7822320306140008218676) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777815) (lf 1044926383753330726) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3359007) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575609) (lf 113263120072776) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 9002839860469435924516) (lf 1040479) (lf 1040479))) (node (node (lf 26939175854093) (lf 3359055) (lf 26939175854093) (lf 26939175854093)) (node (lf 11611185293) (lf 1376296) (lf 11611185293) (lf 11611185293)) (node (lf 128107668971721) (lf 720652915320127496) (lf 128107668971721) (lf 128107668971721)) (lf 7047028777)) (node (node (lf 810731505810817156) (lf 3441023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16443187381) (lf 105565330604086) (lf 16443187381) (lf 16443187381)) (node (lf 53331750412365) (lf 8707691942095406694412) (lf 53331750412365) (lf 53331750412365)) (lf 7852564533))) (node (node (node (lf 4630683653) (lf 16980385985) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910161) (lf 7379472332187444281368) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953542837) (lf 9372080995515052818484) (lf 12953542837) (lf 12953542837)) (node (lf 729161) (lf 882802294725836848) (lf 729161) (lf 729161))) (node (node (lf 10403029131) (lf 3326247) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160359) (lf 102265185058846) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 9002839863767970807850) (lf 843877) (lf 843877))) (node (node (lf 88520417992841) (lf 3359067) (lf 88520417992841) (lf 88520417992841)) (node (lf 864788446778294416) (lf 100066832859176) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1679437) (lf 8560027915313891016712) (lf 1679437) (lf 1679437)) (lf 15906726059)) (node (node (lf 10268893331) (lf 9297870661063897497616) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 139650460008506) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573321) (lf 882793497827508244) (lf 123709085573321) (lf 123709085573321)) (lf 2023543))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 10773348927599102173188) (lf 7084360455804573614104) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564735) (lf 9298167919530025418806) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1062950677867495480) (lf 614427) (lf 614427))) (node (node (lf 5167751181) (lf 3522869) (lf 5167751181) (lf 5167751181)) (node (lf 8560118009301034107016) (lf 9371756724247253647390) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1026937276964839556) (lf 950356288330924052) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7852630117) (lf 9003074054247129382960) (lf 7852630117) (lf 7852630117))) (node (node (lf 6493974569610265067656) (lf 3309929) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816485367955) (lf 9298167911833444024360) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510062301325) (lf 738678309214519308) (lf 121510062301325) (lf 121510062301325)) (lf 130307900154029)) (node (node (lf 10330573028832560988168) (lf 102264245534736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558581) (lf 139651802185806) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728659) (lf 8560054943508725055508) (lf 1728659) (lf 1728659)) (lf 1693418338057388088))) (node (node (node (lf 79790579942186610048679940) (lf 3440913) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 126455112851590) (lf 9371783742546483036184) (lf 126455112851590) (lf 126455112851590)) (node (lf 106115691372703) (lf 123157785346106) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 6567806592340562624548) (lf 8389402717) (lf 8389402717))) (node (node (lf 9961376916589078724614) (lf 3408193) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926672416805) (lf 7600977379558972555294) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 950352990869733412) (lf 57729259970569) (lf 57729259970569)) (lf 1892455)) (node (node (lf 5704425491) (lf 3424633) (lf 5704425491) (lf 5704425491)) (node (lf 64325255864341) (lf 7822320301741961707564) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929432590) (lf 8707601870102859120652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654017630414)) (node (node (lf 483355) (lf 9297978747454954586128) (lf 483355) (lf 483355)) (node (lf 101717107974313) (lf 7822239241346715402292) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002017000365523092) (lf 792723705108496420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816699)))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 1204359) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 9297870665461944008728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11585104751532957843482) (lf 9371846808334429126708) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023623) (lf 792727003643379754) (lf 2023623) (lf 2023623))) (node (node (lf 7379382255801213173892) (lf 3490079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061833) (lf 6862945487022662680606) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575609) (lf 138551887888456) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 8560081975002093977638) (lf 2089183) (lf 2089183))) (node (node (lf 26939175837705) (lf 3539279) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707655931444491223180) (lf 7084360464600666636328) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7969930299079227113608) (lf 747685508200841224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108541542600)) (node (node (lf 954862087049461892) (lf 6346364587667236257808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148056213) (lf 123157516910646) (lf 12148056213) (lf 12148056213)) (node (lf 53331750412305) (lf 747685508603494414) (lf 53331750412305) (lf 53331750412305)) (lf 139104664576213))) (node (node (node (lf 11074084997) (lf 139654889996480) (lf 11074084997) (lf 11074084997)) (node (lf 123705863905425) (lf 98966247473176) (lf 123705863905425) (lf 123705863905425)) (node (lf 16980074677) (lf 9297996782744185028662) (lf 16980074677) (lf 16980074677)) (node (lf 14564368585) (lf 1098975076840013872) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476787339) (lf 3391789) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289445) (lf 116558836432926) (lf 128104984289445) (lf 128104984289445)) (node (lf 11953940565911115702276) (lf 9372081013107238862932) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892581) (lf 6789203556619568693296) (lf 1892581) (lf 1892581))) (node (node (lf 114909770817679) (lf 3375457) (lf 114909770817679) (lf 114909770817679)) (node (lf 105564995911824) (lf 8264979106917989695528) (lf 105564995911824) (lf 105564995911824)) (node (lf 59928551661581) (lf 6789194527430081380360) (lf 59928551661581) (lf 59928551661581)) (lf 16846250155)) (node (node (lf 10671546515) (lf 7527028265980833103888) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 138551351017536) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 1098966279941685268) (lf 114912724066449) (lf 114912724066449)) (lf 8523800631))) (node (node (node (lf 13355786375) (lf 3227913) (lf 13355786375) (lf 13355786375)) (node (lf 1026915284316102788) (lf 98966247473176) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35738356211743) (lf 9372080996614564446262) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 1044942876427747396) (lf 1810643) (lf 1810643))) (node (node (lf 112711552835723) (lf 3506487) (lf 112711552835723) (lf 112711552835723)) (node (lf 128655344107691) (lf 9371765731446508404766) (lf 128655344107691) (lf 128655344107691)) (node (lf 13893181639) (lf 116009618112550) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 8707800052675719594040) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1089971177462849682) (lf 100067101294636) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130306960629901) (lf 801728703997820940) (lf 130306960629901) (lf 130306960629901)) (lf 1135037413930598572)) (node (node (lf 101715631349909) (lf 123154966773776) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543159) (lf 139652204838996) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 6789194534027151147028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615731))) (node (node (node (lf 79791760605869320014209030) (lf 3293461) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 139650460008506) (lf 140200551866551) (lf 140200551866551)) (node (lf 761941) (lf 6567833613938326896676) (lf 761941) (lf 761941))) (node (node (lf 87420906365063) (lf 3547567) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292621) (lf 123155906297886) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877768) (lf 950356289807319082) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047274535)) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716797751741415444) (lf 100067638165556) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912858267791) (lf 6789167508031340363788) (lf 114912858267791) (lf 114912858267791)) (lf 16577896691)) (node (node (lf 12550660251) (lf 9371783738148436525072) (lf 12550660251) (lf 12550660251)) (node (lf 101717107875993) (lf 9371765743541136310324) (lf 101717107875993) (lf 101717107875993)) (node (lf 974937) (lf 882795697656070180) (lf 974937) (lf 974937)) (lf 2072701)))) (node (node (node (node (lf 872488965) (lf 17114816759) (lf 872488965) (lf 872488965)) (node (lf 8191075032088930599054) (lf 7527028270378879615000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 113261777895476) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 882798996190953514) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767399556) (lf 3227941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 9297915704756752678942) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581241) (lf 123158993305676) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348696) (lf 7231916403891613597738) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10035244958226898321416) (lf 3391829) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737416572945) (lf 8264952085320225423400) (lf 35737416572945) (lf 35737416572945)) (node (lf 8560262142083443753096) (lf 828750301493657608) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108541313192)) (node (node (lf 2080579607) (lf 83572547584016) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 105565599039546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750363153) (lf 828750301896310798) (lf 53331750363153) (lf 53331750363153)) (lf 139104664330421))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16980123821) (lf 8265060179407863906358) (lf 16980123821) (lf 16980123821)) (node (lf 14564270233) (lf 1044932980823097394) (lf 14564270233) (lf 14564270233))) (node (node (lf 7453250302387237781643) (lf 3195187) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 139648580960286) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377215173) (lf 116009886015530) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 7010591507102250238000) (lf 1990887) (lf 1990887))) (node (node (lf 114908697043081) (lf 3490145) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284424723) (lf 8265006128515753967656) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912724082885) (lf 720657313635139596) (lf 114912724082885) (lf 114912724082885)) (lf 68726792478797)) (node (node (lf 12282159239) (lf 9297915697060171284496) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 6789140490831622602772) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783927))) (node (node (node (lf 11208417415) (lf 3244301) (lf 11208417415) (lf 11208417415)) (node (lf 1324087979945549830) (lf 100065759117336) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 69823216705591) (lf 109963645616186) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 1098992669026058320) (lf 1728715) (lf 1728715))) (node (node (lf 774698310208405636) (lf 3391803) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 102265185058846) (lf 1417261) (lf 1417261)) (node (lf 13893165191) (lf 116010289201200) (lf 13893165191) (lf 13893165191)) (lf 15638241477)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579237) (lf 139649520484396) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 936836692819181580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 6715425569931664982032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543157) (lf 2064508) (lf 4362543157) (lf 4362543157)) (node (lf 119311307415701) (lf 8707664924895688933396) (lf 119311307415701) (lf 119311307415701)) (lf 8523833403))) (node (node (node (lf 92919001325703) (lf 3490073) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061863) (lf 9298077831044803428376) (lf 31339370061863) (lf 31339370061863)) (node (lf 1144019871287689398) (lf 113262583201856) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305045) (lf 9002803831672416895012) (lf 15101305045) (lf 15101305045))) (node (node (lf 113810124955783) (lf 3260741) (lf 113810124955783) (lf 113810124955783)) (node (lf 11611234445) (lf 139648580960286) (lf 11611234445) (lf 11611234445)) (node (lf 110514274869385) (lf 950367284923760682) (lf 110514274869385) (lf 110514274869385)) (lf 15638257863)) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 112162266251316) (lf 134702591025331) (lf 134702591025331)) (node (lf 131405532717199) (lf 6567833600744187363340) (lf 131405532717199) (lf 131405532717199)) (lf 16846315699)) (node (node (lf 1812111373) (lf 109960827043856) (lf 1812111373) (lf 1812111373)) (node (lf 106115288604825) (lf 7600896326860307644468) (lf 106115288604825) (lf 106115288604825)) (node (lf 974919) (lf 1071946882005975076) (lf 974919) (lf 974919)) (lf 1711436586065756252))))) (node (node (node (node (node (lf 155655) (lf 16980549869) (lf 155655) (lf 155655)) (node (lf 1279072873453092876) (lf 138548129792016) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 864792845361676440) (lf 9371810779537410097204) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827033) (lf 828753601639153702) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325701) (lf 3473693) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 7231952429390097743908) (lf 16980353229) (lf 16980353229))) (node (node (lf 927828394254614662) (lf 3391821) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686285) (lf 102265856147496) (lf 11879686285) (lf 11879686285)) (node (lf 114912455598217) (lf 1098994318964588586) (lf 114912455598217) (lf 114912455598217)) (lf 15503777959)) (node (node (lf 117108257235077) (lf 3359103) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092016033906830) (lf 7674647252368028483596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566565))) (node (node (node (lf 2483134469) (lf 17114833121) (lf 2483134469) (lf 2483134469)) (node (lf 88521357598865) (lf 6641602569237720039448) (lf 88521357598865) (lf 88521357598865)) (node (lf 12550758555) (lf 9298167918430513791028) (lf 12550758555) (lf 12550758555)) (node (lf 6510288969) (lf 801737501433020464) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885804043) (lf 3211559) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824393) (lf 9371720695450234617886) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953526449) (lf 123159127523406) (lf 12953526449) (lf 12953526449)) (node (lf 15101272225) (lf 9002812842170206535722) (lf 15101272225) (lf 15101272225))) (node (node (lf 88520417992845) (lf 3424599) (lf 88520417992845) (lf 88520417992845)) (node (lf 97318390276241) (lf 7084369471799921393704) (lf 97318390276241) (lf 97318390276241)) (node (lf 13758980235) (lf 6125057697579801018376) (lf 13758980235) (lf 13758980235)) (lf 16040960235)) (node (node (lf 2080563207) (lf 6641539514444890226704) (lf 2080563207) (lf 2080563207)) (node (lf 34638441930791) (lf 123157785346106) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 792721505279934484) (lf 114912858317001) (lf 114912858317001)) (lf 1103514964915290292))) (node (node (node (lf 1006706695) (lf 3293443) (lf 1006706695) (lf 1006706695)) (node (lf 10773132750418941878276) (lf 138548666662936) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 138551351525548) (lf 9298113876334496874550) (lf 138551351525548) (lf 138551351525548)) (node (lf 1007699) (lf 882806692772347960) (lf 1007699) (lf 1007699))) (node (node (lf 3020038157) (lf 3391797) (lf 3020038157) (lf 3020038157)) (node (lf 8560118009301034123428) (lf 7822230222052832739358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 954875284611965060) (lf 122606285127700) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7852597349) (lf 8707746005082144538672) (lf 7852597349) (lf 7852597349))) (node (node (lf 114909770817673) (lf 3342691) (lf 114909770817673) (lf 114909770817673)) (node (lf 11289920815357093109778) (lf 113260972589096) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130306155323589) (lf 6789068428839538032652) (lf 130306155323589) (lf 130306155323589)) (lf 13429720636300764741676)) (node (node (lf 10330573011789929414664) (lf 7527046280379342618640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 6567806583544469602324) (lf 696403) (lf 696403)) (lf 1693418338862825560))) (node (node (node (lf 40133852274697) (lf 3244303) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875314855) (lf 8264979098121896673304) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 113262180548666) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 6789149506826970382372) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891648401540) (lf 3277119) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926403964965) (lf 9371810767442782191646) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 129756533358700) (lf 57729796874309) (lf 57729796874309)) (lf 16443547845)) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 102266124582956) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465414) (lf 6493992581253686394892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758)) (node (node (lf 1269787) (lf 9371756716550672252944) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 7379517383576880857140) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 9002893894868871446548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980598971)))) (node (node (node (node (lf 1138821) (lf 16980549869) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399830) (lf 6641539518842936737816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11584834533905444192282) (lf 8265042163909842763828) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728711) (lf 1062940782262845478) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3408159) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575601) (lf 116561655005256) (lf 12953575601) (lf 12953575601)) (node (lf 778271) (lf 9002893903664964468772) (lf 778271) (lf 778271))) (node (node (lf 26939175854089) (lf 3408207) (lf 26939175854089) (lf 26939175854089)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 720654014831771656) (lf 128107132035209) (lf 128107132035209)) (lf 13282128667113555558440)) (node (node (lf 954846693886673028) (lf 3506559) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973625493) (lf 109963377180726) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523155985) (lf 7674701295563557027852) (lf 44535523155985) (lf 44535523155985)) (lf 7852433461))) (node (node (node (lf 4630814725) (lf 17047716064) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954577) (lf 7527046284777389129752) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953542829) (lf 7084387493895012302902) (lf 12953542829) (lf 12953542829)) (node (lf 5973286937) (lf 936845490254381104) (lf 5973286937) (lf 5973286937))) (node (node (lf 11476770955) (lf 3162411) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 105563719991326) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940565911115726917) (lf 9298167936022699835476) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 876647) (lf 8707746001783609655338) (lf 876647) (lf 876647))) (node (node (lf 97316511015049) (lf 3391835) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995944616) (lf 9297978760649094119464) (lf 105564995944616) (lf 105564995944616)) (node (lf 59928551710733) (lf 6494001586253917896712) (lf 59928551710733) (lf 59928551710733)) (lf 16846282987)) (node (node (lf 10671562903) (lf 9371657637358869921808) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912858284177) (lf 936836693356052500) (lf 114912858284177) (lf 114912858284177)) (lf 1040503))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927599370608644) (lf 7379508360984463310872) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 35738356244535) (lf 9371954895824997842998) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 1098979474886524984) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1342130966025822218) (lf 7084369466302363254814) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 1630279) (lf 1098994317488193556) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 8707691962986127622194) (lf 7315693637) (lf 7315693637))) (node (node (lf 7674566190327676371080) (lf 3342697) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102816619585683) (lf 138549740404776) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306155323533) (lf 747685508469276684) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605)) (node (node (lf 10330573028832560971784) (lf 109960827043856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 123159530176596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1744981) (lf 8707628896098669903892) (lf 1744981) (lf 1744981)) (lf 1693417238545760312))) (node (node (node (lf 79791760533807327459983364) (lf 3522833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981128999046) (lf 9371810764144247308312) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 140200686117047) (lf 9298167921729048674362) (lf 140200686117047) (lf 140200686117047)) (node (lf 794717) (lf 6789167521225479897124) (lf 794717) (lf 794717))) (node (node (lf 9961593089371192508422) (lf 3440961) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 59926672416781) (lf 112160789856286) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 950367284521107492) (lf 57729796874249) (lf 57729796874249)) (lf 7449944167)) (node (node (lf 1677893637) (lf 3449251) (lf 1677893637) (lf 1677893637)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644899552838074382) (lf 9002749775282748817420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1144045712696983758)) (node (node (lf 3959676955) (lf 9371765723749927010320) (lf 3959676955) (lf 3959676955)) (node (lf 101717107974297) (lf 8264961099116549947444) (lf 101717107974297) (lf 101717107974297)) (node (lf 729171) (lf 801730904363253796) (lf 729171) (lf 729171)) (lf 16846315707)))) (node (node (node (node (lf 1204363) (lf 14093884496544902529118) (lf 1204363) (lf 1204363)) (node (lf 88521357615247) (lf 9371657641756916432920) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104749883086422042) (lf 7822338320538517733428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1630359) (lf 801734202898137130) (lf 1630359) (lf 1630359))) (node (node (lf 7379454313395251101828) (lf 3522847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728186064937) (lf 7084306415907579953182) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691323553) (lf 139651399532616) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826975) (lf 8560118003799113007142) (lf 1826975) (lf 1826975))) (node (node (lf 44531361882121) (lf 3244369) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 7379508369780556333096) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 765699906710355976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542568)) (node (node (lf 954862087250813060) (lf 83572547584016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16443154597) (lf 1490998) (lf 16443154597) (lf 16443154597)) (node (lf 53331750395977) (lf 765699907113009166) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576181))) (node (node (node (lf 13221568645) (lf 17047486656) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (node (lf 16980074669) (lf 9371783759039157452854) (lf 16980074669) (lf 16980074669)) (node (lf 14564368537) (lf 828760198708920370) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624270987) (lf 3178801) (lf 13624270987) (lf 13624270987)) (node (lf 101716168319113) (lf 123155906297886) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 138553498501216) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 7674647272159237783600) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559503) (lf 3408225) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446778294416) (lf 102265856147496) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100344827939109294114947140) (lf 8560081958509419560968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15772246187)) (node (node (lf 12282159251) (lf 7822176171160722800656) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 139650862661696) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556881) (lf 6272631656766815633428) (lf 123709085556881) (lf 123709085556881)) (lf 17114783987))) (node (node (node (lf 10134610055) (lf 3293449) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682362613892) (lf 9297969744653746339864) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 69823350956087) (lf 7822284280641524072506) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 1062957274937262148) (lf 1810635) (lf 1810635))) (node (node (lf 95117487743109) (lf 3178809) (lf 95117487743109) (lf 95117487743109)) (node (lf 128654404575370) (lf 7084387480700872769566) (lf 128654404575370) (lf 128654404575370)) (node (lf 15503794375) (lf 122606687879206) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8707908139066776682552) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638256168252833928) (lf 3162479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1089973376486105234) (lf 112161729380396) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8707854109071898132676) (lf 828750301762093068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930401964)) (node (node (lf 101715094446217) (lf 1179664) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655849) (lf 1835104) (lf 3825655849) (lf 3825655849)) (node (lf 102762089264516544363790356) (lf 8707655917696434176020) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615723))) (node (node (node (lf 79791760605869320014209028) (lf 3375385) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 7600977376260437671960) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200551866527) (lf 109964048269376) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369933) (lf 6789194542823244169252) (lf 8389369933) (lf 8389369933))) (node (node (lf 113809185431687) (lf 3178821) (lf 113809185431687) (lf 113809185431687)) (node (lf 11611234469) (lf 9298167906335885885470) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 950357389318963242) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927719)) (node (node (lf 3556941829) (lf 3187075) (lf 3556941829) (lf 3556941829)) (node (lf 12416622771) (lf 102266661453876) (lf 12416622771) (lf 12416622771)) (node (lf 131405666967695) (lf 7231889365801174908940) (lf 131405666967695) (lf 131405666967695)) (lf 16846332147)) (node (node (lf 12550627475) (lf 7527136352371890192400) (lf 12550627475) (lf 12550627475)) (node (lf 106115288703145) (lf 7084387492795500675124) (lf 106115288703145) (lf 106115288703145)) (node (lf 729111) (lf 936838893184614436) (lf 729111) (lf 729111)) (lf 68727732084845)))) (node (node (node (node (lf 1409359877) (lf 17114816703) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104918) (lf 7822176175558769311768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845889723) (lf 8265096207105371308084) (lf 16845889723) (lf 16845889723)) (node (lf 6510288981) (lf 936842191719497770) (lf 6510288981) (lf 6510288981))) (node (node (lf 1138699) (lf 3260709) (lf 1138699) (lf 1138699)) (node (lf 101716168335525) (lf 9371702681051725103134) (lf 101716168335525) (lf 101716168335525)) (node (lf 12953460897) (lf 9298167931624653324364) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457348688) (lf 8707655929791062081578) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389073414974177288) (lf 3424597) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369121227708629008) (lf 98967321215016) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1663051) (lf 936836692550746120) (lf 1663051) (lf 1663051)) (lf 128108407095464)) (node (node (lf 1677910023) (lf 9297843639466133225488) (lf 1677910023) (lf 1677910023)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (node (lf 12396644407632502292552) (lf 1098966279539032078) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 134705544077493))) (node (node (node (lf 11074183301) (lf 3195139) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079192) (lf 112160387203096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16980025517) (lf 112162400469046) (lf 16980025517) (lf 16980025517)) (node (lf 1008925627771322520) (lf 1062947379332612146) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1155085) (lf 3227955) (lf 1155085) (lf 1155085)) (node (lf 128105521225897) (lf 6715425577628246376478) (lf 128105521225897) (lf 128105521225897)) (node (lf 117111478853765) (lf 950352988990685192) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 7674674293757002055728) (lf 1990891) (lf 1990891))) (node (node (lf 97317584773261) (lf 3514795) (lf 97317584773261) (lf 97317584773261)) (node (lf 63225878470707) (lf 7822320299542938452008) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306155323595) (lf 6051198665889813790732) (lf 130306155323595) (lf 130306155323595)) (lf 68726792429645)) (node (node (lf 1253401) (lf 94567664025616) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1638472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322190992) (lf 7231862348601457147924) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577781943))) (node (node (node (lf 13356032135) (lf 3293453) (lf 13356032135) (lf 13356032135)) (node (lf 1324114369164148775) (lf 9297978751853001097240) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 69823216705567) (lf 9298059835337991585850) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 1062977066146562152) (lf 2056403) (lf 2056403))) (node (node (lf 918813498284261508) (lf 3440955) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 9297996769550045495326) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035941177416278150) (lf 122607358967856) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15638241445)) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 7527082324569524437036) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 1044923083876270092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1648386740300103782)) (node (node (lf 7969822190145161576596) (lf 6862999522521609830416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639465) (lf 2080894) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 9002812830075578630164) (lf 121510330671253) (lf 121510330671253)) (lf 8255332411))) (node (node (node (lf 110511187370119) (lf 3522841) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663433) (lf 113259898847256) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019871287689374) (lf 9298113881832055013440) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305037) (lf 6789203550022498926628) (lf 15101305037) (lf 15101305037))) (node (node (lf 711647915559436422) (lf 3293509) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 15906218155) (lf 9372080983420424912926) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035271) (lf 950373881993625642) (lf 128107132035271) (lf 128107132035271)) (lf 15638257831)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170917) (lf 113261777895476) (lf 12148170917) (lf 12148170917)) (node (lf 131405532684431) (lf 6789194529629104635916) (lf 131405532684431) (lf 131405532684431)) (lf 9224480056519836713138)) (node (node (lf 156132396138508) (lf 9298059812248247402512) (lf 156132396138508) (lf 156132396138508)) (node (lf 864792845495992488) (lf 8264979113515059462196) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 581655) (lf 1098968479770247204) (lf 581655) (lf 581655)) (lf 1711436586065690716))))))
set_option maxRecDepth 524288 in
private def p29311 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c6313859d0d3541be2348ef0a0db19bc8114fb78b923eda835d023033a2504107889791ea225a834c67f0b6e1aaa469c96f11a5419e337862b20460724832c939205325bc43d498f931e409a7f8cff1041d407e22b901f20513fb67f68986a083410444650638aee1da2830c7eb0fd21b0282fc039031a40c600b80e4912b22548188486a0bb1a543f684771049416e2e486830bd141662e485e8a0af12dc2f250558db21d52829c205017e0532828c5c90bc9413e49f893ca09b07b4101504b840641264418878a08f07a40ce8fe7041d027678081c88137026c006809ca08b05cc803c5c7200d410e3ec87fca0771a3481d5041931224d2804c68d201140fe34b846d207b06ec10f503b8d3a24d44c49009911a261c8045039927e2224101503783e603c410e491d8c4a171c48e5035890a40ce49e9031927e23c2817c935205b26244c3502b86920f0a814c68d0f6a115c40c50278d1a1ed42308818a04b11cc0dd8ef0a04718ac34e50219032407e4c38989203b23ac242501b83de1f6480cc68f03520cec22d841311ba25fc447820ea02f135428d501592fe25f2809c68f08a207bc10750119302247c2ec500f924224fc4c187fc923f25bc48f500d8d1a1f4c7f48819201725f44bf898a923b17640e4891d12fe21e2804c20f0c022062803c5d9200b247c4b788850405400e3fe869d1e1f3c3c4be50018366077a7ffc34908953ff63c087fc9ff724fc44a4ff9889a083a7fbcf110405220e4bf88829feb24f449f89729fe711547758ff1890a3fbe4468fed931223aa7f5c1b30f7a0f0a7f4c7d30ff93f9e101888d1fcb26244404fe3835e3bc279cc6911e713f860f9821e9fbf00bc1254fdd8d0612dc2f34fdb87ca18c40e64707815e3cea382c7070e0a186a78ec7071e393f661ff83b71f6b186c3838fb49faf1afc0b283569fab1aec7e9c05304d93f4601c80e49f9f25cc43ec93f10f93f3643f88989f971b7427d871a9f9304a406e4fb3874e1bdc7d94f8f8dfe3e3a073c2d30172199a071c0e3001e039a473c8e712b222ca7a4c80908951cce38187331e9209c27e3c72d05a93f16015824c9f871b6437f82a90e2d3f06009826c877706bc1dd847a9f7f1b9c3d14fbd8dfe0aa47b94fbb816e15ec07f80570c353ee610c847a9f6f19f42f44fb580be09b27d9c27704bd3ec605a82d69f5f0afc19a4fad8a6a12d27d5c6671dbe150c0724fa98ef20d527d3c80b089523fe49988fe8a8b15142aa86669f4b150c3334fa385ea3e8605782d29f3f136400c4f9d8ba612ca3a2c7210e893e6e31a861a9f331b6438b4f978082178c0ca4f95875e09aa7c9c6db0e2d3c7602f826e92cb010478e484d909a25927c8c1f903ee00627c7c05904e10b3e39182ce9e973d2c12e4f8d931225a27c5c0c90e8d20ee41d800a9f130e8c1a1483f907e002a7c3c6e50ea93e1639a86669f07154c2664f818da6174c25a4f7f807e0e5412c4f7d8c6a17a245dc87110ff25dc45d484f909e21fa7bdc82308f9258e42489629ef322fc4b388b09eef017c30d496192b22582422c70304d920f60ad877311ee23f441e8845117621cc1a283d902f93dd601d830d04a13dce02c826c92ab21344aa48a592ee22927b8c0430dd6095a7b7c6f90e2d22a62e787710f4d210e42188a8928f1acc42689469edb00ec12c4f6b807e3da637482589ecf016c2bf870109bd1cae394872b0ccd3d960de83c69ec70d5c00b82d89ec30d5c35f82d89ebf1b9412c4f5d8dd21de412c801106a93d6e40487a29eb31cb416b4f5782b60d02460c8451181216e457885a9eab010c37584c89ea7010c7a8c6eb099521d639682d89093212443a48af92ee22ba45ec97911793d3614283a31e993d3e342844a9e9b14747a5c00706893d2600982d68ac318341e3455b8ac2195c2ad485f9266217a42ec85d11f7259c47d4f478ef20d5a7a2c0430dd6095244ec96711393d0e368802b049d3d0639b80bb05b13cfe0b083569287210c4a186b29e7b02d479dc73305ad3ce633e86330d551d6e18987578eae1adc3ad4f378096098279ac98911193cce37c87149e631b7438a41058cc61562081c10300260412797c0491e5b1bd41304f2b92da25bc477471f8e3e2ba2482c95d12093ca634886390b721aaa793c6e709951c7e3868a9a8e3b1c7c35a871c9e4b1a442e486330c35142614082751a5913ee28484fb0c353c8e39987688ecf1cbc3b347f18fe21fbc3604f219dea089478fc1f30031147637a82628a2f147430485169e3b178c37384cc8e5f1cc439786669e3718f40f04f198c7a078a78bc9371e2b25fc48e4f13923e25bc4424f1191063c3e4bf89369e1b148429c4f0b9bea0ac47164f099a9a0ac46a945fb8c0217ec40c4f078efa0d5a782cd2f1a6a0a1469b476d8e660b6a3b5c76d0d761daa781c1cd1e0322344c488769dff1a3c0f787dd04223bf640c898f912a24fc4c74efb8c361efc3604ef983da104a0f2c7370ccd076e0f2860d03b53bde21380b905b13bd60da81f104493bce36d87148e9f0f74242474b8e961d3c3604eeb8d1e07a47754ef183ea087a777c33b07553bb631883d90f953bae22a8ee29dd307740ef808b07fd3b9e344861f0cd21a72772c21f03e20632771c1a9041d3b86335859b0a713b7e05680b10ccd3b7635b8edb807e096276cc16106a9) (ReplayFast.packedGroup 6 0x205e34688168adf1a2c2b7456d8d1615b22b3c68b0acd15ae345856a91c323d447048cd91ea2332328c93f0ca1212e49f884a911324fc444484192ce210242ac96710a920fe4bc883e91f325e447c489b92f2226a484c95d1211249e4b78926926325bc4b648c992de2322494c97f1251241e4bf8906918f25fc46348b592fe22d2495c9891255236e4c488da91d323a44ad492f91d2253a480c8e912012466499891890af24cc42b48d992b22362439c95910e520ee4bb883a925b25dc4ab48e392ee238a431c97710c51ace4a286b28ca324c4328492b925a1942494c92f0ca1180e4958602924f249c301484b9252180a005c84b00152106420800aa2a71ebc85dc7dd03de42ea7adc6db1eb545460d4820f8d1e083a8a7c62b0d371a2434d514d86fa1de40b183b106a9415e31a868320ad452e0d7821e90371a3440d4eed8f663bb22f2c6850bc941a63489068a22718f48894fe18d2e3f827c0c02d1f013d761c28f5c9e471c0c791477f8b961dfa0b3c5cd02cd1aae34886aa8bdb17242f645e78b92179a2f5c5c90bd5160e34985828b0b1a4c2c245818d2616022c3c6930b0d209634a882484471a5c111421d8d2e087210fc697043d088634b8220a26b18e489a50b388e642ca77ac6971de945260d681dc844b1a5c112514789ae186a8a2c20d0c9a15a28a1c4d50b5e146a8a0c5230ab944fe0188092a27b11e4329513b8d7a1c5a2f2c5c90f36179289cc69309aa186a89bc1df03c6060484750378d2e40da685c5d31a1524f63c8893ca26b1a4433f85b30d5544ce33d904ca25f1e44897502383d2263a485c93f121524f62e3867b127940464908982927b1ff40bd901090f71a24811893d127224fc4b7897310f64342836c68920d944c607880f500314266318867b2131434631883e700d61c34868512f8cf643ba896c1af1de11a76344869ca2570f5c3d987caa2531f64801512787821ff2892d04b0389448e11581dea24308ac8124fe38d2208ac7f1511f8f5e1f4c33d878b12fa1ff23e3c96b0f8d44761f78189213d446e347819d041d446633a81732099432634490c89f1b05a482c490d9f1a24323f2c7e50fc61b02481c96f1205445e83281c4a22b2504826888b91ea222a868d0d10399444e0d78227011a077284ac68d0fba42524c3c7cd12d226243468987103122fe4b388bea2233fd43e6510f910a40a40e2510d8fba1a3422e87b51031442e33787dd207707b422f903b0bee44262fa8efca20f1f7422e907ca20b03246ae412380d2048a881c3d722031ecc3e6507b8c6e41ea87fc0d90031175e2e385d6a1fb032410250fb82e2435e86b848aa1f305c433a878f1239434630087cc90db220c4764123a1a2048c481896f10d943de3868b6ea1eb134427a50ab8cf242aa879c2351e51401e33a9006a1e3201c2ad50ef82f6401a446c17b0405122622c87af07c61a3c0ce863109122232423c00b1266211a861c475218543b633781e920d71a3c835507b8f3a41ea875c19d039117a62e486850bd13fe63478ff8a1d3149c3334ff98f5a18047fc83c296c702fc0a849c3938603245b150e782d2080a771c68f08c23b8a872c1db03ba06cc1ff50e38c7a02340ab81550156039401e80390a2a438630b81dca1bf220c4354921927e2482437c8f510dd437602d8100a1b726244864a2d80ca01a451641cf806203720e2c1cf0bee071286cc64f0c82080a86bc1c921ab40a447750d38b8e188c0bd878f0cea176282bc5c920ad3f762e48fdca1a31c34316806909a2164c27a50cf91e6122a819c689210240cc3a749bf863a26fa861c3492185179625e85e49efb1724342879d1ef9421e3129086a0f71724342907aa19706bc34b8227043a078c0ef80f121953c1674a829b1e09433602c8268a19705fc84750c9a102431e49e893f11e2122a244c98911d625a443b84890f9a0a640e650c582e6080a7f8c68f1fe1430e1f78feaa183172483d497d8f960f061e0897c9fdf11440ce84851fde404a85fd01511d942f633d817120ea41240e450bb88be3bf63468efc9f9f18c47e750b98c6219ec2e381730f12176485bd0910f9540863469020a16b1f4c85850998b8e05cc84c41838316060c00c50b38d2e06ec0fa8224a1631e2c80150af83da41d2856c6170c2a0f0a855c0c9040142a62918666911b22344c3820f0c9e20627e7c1c91f9e1f2a853c17b0cea1e3c80343c192fe25aa1dfc3bf0c320f02852c889127e260a851c7d921431e2c3fe4efd9dfa083a84fc1b3213b18dc0ef509b8b8e42663c485d8a04b1a5c81250978cf618c43c49044a12b1ebc22990209fdb3fb4243503d8c6e416a329c65b0ca640f2815c4752055424e0468f18a1233c544b5508f810201e400c508d8f5e4032801c6890c5219b480148d18756104c46888dd92fe2372467c989119d422e4b587ca924b262449286028f6f1edc3dd86c0a113193c81345e98c6e17a2479c8f511e5244e4ae8912a10f05cc0e4498f8d1e11844c7508581923582841c3f903b53bbe3d983d11ddd4206314866f0d3941fe2278484a0fb0cec77c4ef18d2e11dc778507b831217a283cc6ff0e3141de3e99026a0eb05c410150098dbe094a7f2c1e90fa6117c1018fe5201141be34b906ea0e71a5c2369073009e088a839c69708da40fc7f081f10031263e3e9898f1dc5)) (q (ReplayFast.packedGroup 6 0x19f495187791db24a92954c6e10f454a8682892a120b14a9e34185eca54b1e8c37385e6a54741648288161254301040c64fdd8c6a3f7294fc039007a179a898c1b522623c7e0da8223044206e478f526580764992926c0ab020124760b9891c8d674934359529d8e1e24bc451529b83ea088294cc60d0c2e14627faceed1fea41b294bc4dd01ee160a0dac1f1036a087a8bcc66922f14a563b284b0a52706d483752918f960f044005257a1a605ec19d9256a51f24dc83645bf8aee16fa946c1a112f14a2e01880dea51316342b5c5210ad549e63c08fcea337188c8cd48d5a4f223548e35171837245c2883d10711ba262c88652878c9e081a942c6230c5a29ca92cd25906e54a0e31c85b90a354a0649887cca4ff18c40339186a4fb05cc52a50b7a16e175293cc1a924f13fee295866691ab3fec46a527b8f1644a293cc45b1ddd4546336924e813b06a404e9150a01f19cc3c4900f0bb149de08385b101fd1fae3f58824a4eb176492bd25706e549ce6c282e51d4149c63a087fea4df1ecc3d78c54a49f1e2c927526d8f161e2460f526b85be0bac6bd5269a4ce2aac22f8b8aa4cf11742308aac8a1b18a42864a81833a027488d450d8c4618c454044ff8a1a13fc30d46fd8dfa1bec30d52658dca0c4412c45d7895a175a931d0111fd149863e58ff50d35497e3d787b314c14976318893120521f3430081c886030c047ac525b8c461e2433991b6a4b323344ba52579242232a92ac78f0f162a12929c60d043d49463c48bf2a49f25f4851524d818a211a925c1ed0cf6081269dcd3b1a1e04546cc52498cde18a490251f18cde47c2923c66f127e3c448f8524581220fd40d98f18a48705c44bc522782e2489a805c7d308be456c8058818a1771ebc0ce90baa4833c5c869419787ce01940e24191832e00440c8523f82e625e291ec7890f9548ee37f8270a4731e243fe5237a2b648d680a888ea467003c04a5231a02a1ff2917c17107c225e2005c901001548b62bb85c09f0f1cb47c3522b82e619d40f48ff720d948a6788906ca44f0f3c0e4513f80a644fa912c59b0b3a2daa8ddc78b2375488e334869aa4433cd48e3521f8e6e02ec16b521d8f5e1f2a389c7110e261b028e2c0eb238a15aa90dc0eb0419486612a800d04d91d9648088a28ec71d943b186c081f707cc07d821ca42f137c30d51658352459290ac7d91255484e493898ca39b473410652119dbe03726c8c4ad1b21483e79a8210a41b1b6c779920b8d7a1e8a904c6e70989238620988e11309481e8f892059e221a72901d04f0d3948063bb87a2a3ff011c00551fd815603728fdc3d10f9547e649887caa3ef1fb441251f58366078a8f9c07d036207728b5c883202a45aa8f8c1e9040547be290892aa3db182c30c81dca3d700f426351e98c32077a8f3c4d1229d45e68bc85d8a3cb132c371855ca3c71f0c72651e18e1a440a8efd0410d35477604581daa3b7022c0f151d986a21dfa8ebc6090c2e07828eac1990419474e37584cca3a318640f1493b922624ea8e7c1af03c547362ff8568a3971d742c6914ea39312ac28c51c788b607bc8a851c58c9a083226ac4d50b7d470e02982c6a38312ac3c09050a37f06841ec9086a37b11e410f51bb87c21f2a8dcc0eb12b546de85b85d8a36b00f426451b3a08e0b32790d0291e41463631787810bda12ac27b918d09e546c62ff81cca35f1aa412151ad8f7a11e441251ab9212221a8b2c1ef22c946a60278094a34f02548d2c01503191f963f28666a34715dc41251a187c207248cfc6010f95467601c80dca337434c3c790b6a3331d2c292855686971ee41a5877ea113193c40c4ee39e6a40b48448ee2a32f262c80a915aa32b18c41f0911e902f1f4c3d78816a32707d41125191806602528c7c01703193c8644889111e4146362ff87c30399462e3ee91898f5e20627c6c7811f1915f6397857d0a5544061ec9100a30f06841ec81cca30b13442b45183806e131a8c0c6e10ea945fe05580e49e5f06f479750f1a0ae12dc878517d833a07a4106517b8cde1a740f489351e6a08328bccf15126e1a728bbc8cf1ddd45d6074856aa2e724dc34d5171836a00628b7c7af0fa620628b6c21d03ea11f28b5d0d90ff945a605e8018a2cf26043fe50918dce1322845d0910ba91eae29185808f4b1eac35c87a4923b18943c486730bb2247478a8601211545963ee845b1df9458e2268224a2c3211c359515f8dba13228aec63520b1456e33d9042a2b310242235157825a020c4b64f6584ca3d928aac0430dd609628a7c5210acd451627287cca26f220c4ae50fb8cde453a877c349077d420602084c8a0e7148c2c1507189aa144a833c16920b5411e01980370bcd41160de8fe580aa186a7efc78102d217aa7d6c03f0bd53cbe0db80189e431a2c8a24eff8c6e44da772c3db21f5048e2c98122937f19d48774989837641ca4bfc67b1fc925e6344906692ef1a3c823496f8cea411241ec361107925b634b8f2092cf1a5c772495d8cf641d24adc45f1dfd2566344907092af0c644df494f8dae3f7a4a2c67b1fd124fe34490808e8b1b143a249338d9e3eb2284c27f0a1123d61438f2e84231a3c10846a18d121a822edc5c70bb515a634585688bb3171c2ec45d58b8e175234fc6890d3d20663468818842b1a3c10a420d8d1e0832109c68f0425) (ReplayFast.packedGroup 6 0x4e66006800f01fd405e31c85ad202d4e5e4ab831b1601407622c901d27233cd48169390a04f11647f8864f204102760d081c9013a21dc327902d204d4e5671a86a91d913b5676a8e4ca7270d5c1e4501d87ca40729c8c4592312193c88d4f0188a206749988f011fb53b563548ed4a71f18c41f287cca2931ecc3d78c3885b30b6435b8258a1171a542e486850fc23b7a766c0d101ae0062763c63703024522757c62321150d361a681669d233a4475782ed05be3aca757cecd05ce3a826c2cd850ba6350a74ece9d05de0b847574e9d9d8e0ba474e4167835a059a9c6c6050c26077a8f4c60b23d14e2e0d88060a71318442e5835707894d7e0d9935f03c5438630490e0a70f146c28a86dd09994e164c588dd08254c062e38671125101de0c4938080eb01d400080768f9306cc98045f58f9217d43e7508ba1161f3a90ac1ef24294e0e0d9808b07ea078a9c0c3fb23b901fe0d8807f03b942de3168671095a1e3c85b537f81220fec0ed500d88a61ebc338878920194df631c85ad0d552a963a08aa4a6f7088c110860d0cb61aaa9bcc6770f1212b48219377a02217529bac6090d554dce2d886ab0c1218342c186630439175e33885d684930a34124501983de406287ec67921f9489e0d09226a6e31b6c7b74d2f86c234ba880c6312201461e318918688231b9c208513f854e44fa966c1af25990be605782f89da300d476852858c624a128dec0b505a524ce0dd91bc8efb00a4499477b8ef61afc35e87690efa2092837c1af20dd4d1e31993469ed70e6c7b545e58c6a17929b7c7dd08a64622973c3f303664b9a9b6c3d51fe54dae311893ca6d305ec903506f845241ba7cdc5c91f354d9e2bc87688afb199c05b857ca0571ef4815497d8f5e25f47f4512f80aa13f426f493da25e193c49e536583ea1a5c3f386870ccd4d8e0fa821ca6c3089c0d781e3206e423a903c6690c3e481a9afc60b0789403e30f900ea6bb18cc33e9050a6a340443fd4dc19b76378c1ae8dc09a4f0acc12a45099a4e4d442848e69051634ca9add2991e314d6622f88190c02083a9abd3551d560bb474d535585be0b9c761534d8f7a4d329a9cd7f1b1a0b8c6ba53519a4e34dc73c82791d294d3e15a933ea69b06cc30d534b83760f1a9a4c3e5255903ce07985290b054d1e33e85e68823178c265440f8822193c207496f801a0632400c62512dd1fee3fd8641100140be836902f221941ae320864f20d54c4608793109f0700f43718f82a4331bfc14e86df24310c0605783008e731ce4360534582760cb289fc13b227d4d0e0298092a5a300ec968534199a6337c16f8cdaa67f1b7c99ec03b04a94cee0998102a6731bfc13553378ee60d1a99ac28d05d62c021d9c6ff076609aa999cfcd04994cc60f7911aa65f1b7c15d803504a94c861579320a65b228442b806ca6534ca4979532b80e24ca642b88a0a61312049844b6b8a6a2daa993c45f08ba2b4a992c6ff04dd4c8e3b9815b06894c8637f931f80a609ba98ecfcd1ead4c6e02993198dfe09b298bc04700e14c560df806ca627042c988c04700d945963da9164a61f11fc1e1503b8cf61f6481d52ff80924bfa422c2a700a62112986c40b07420d0a985c04904c54c2634a8691106d4a76240883684931b2c377929d04914c1e377870ea60b046c18f53038fea20ba980c3ef03c54bfe37b8260a5fb2af45e680eb13b54bee2778b089e5b012c79652f983d219bc10052238c3e488a97bc261115b1c3c49788aca5eb1c0c7b952f3804e091a978c6ef0d964a7497850638e4e1c0c83152f1804e092a977c6ad0d5e1d1a976c07125d7240442c52e98c7608d483452e78c7608dc0ef4c99a5ce32242c88c989d9f0da41af8e749d033b3c1b4835f1d013b3e74583631d9d4b9e2c6859719194b963938752a5c701440e892d68fcb1a1c3f252e18a161b7401b84caa5bf057c0598018a5bb016495752db837611b41168222a45318dc040818703b93e2633790350d3934be3b98f8885f30be401d80e4824703ac0914d298d0a1a1c2664d279a520a3414082991a4d34a6694829304f634ba694d2291a510e4637483910f4d4b664eb80c9178943de87b8b00a5af00cc04c52d5801a00540c74217842e02cc07f52d383f6199a968c6e504a94b3e4378940a59b08a410f52cb8dd2094a466c78f119927a606680c713d14b261fb8402a3bf477c106519d9dbe4672963c879110607fa962cf11040945ce44191729fef3fdc34e48cda1a605ec49188cd06e93a467398e9105c639f2961c08700fa0062960c2e71b6548a61438e64a07348a48574ed185660942741c3732072232a73fc0170329377e76f929f01b9376e6ed83d907a228d26edca3707c22dd26ddcddb1bbe3a0c1b68dba9bbf0dac1b48dde9bb73b446ed836f1cfd35a69608d6905be35f2853c623214d4b0617282e11ce939b66b98e9905d639b295fc0f90ed14af601c8194841319e4066820683ff07fc3218208a5771bec3e052b98a260b0c28a52b78cd61a6a95ac4712261037e01e80ab01bd4196315859d00ce1a848329186a56700fc2f652b1807e010c2f35111a2221a6a957c2710f761c0c41252ab90b224bc3874913926240a495548939126244c448868f01d6134449386458c8a15a2956c63103914aae31892ab1dd90fde1fb8b84a5573e340e452a58c66))) (q (q (ReplayFast.packedGroup 6 0x3ce433d878b07ba29dc53885b313a129de2d489d094e318cc2e489eb147f1a543de81b323ee186c38084df208a017c87083c902d20ce474145f3889a0f743c581e9127a4db433d8c8f133a17cc8fb87bd14b917ce79c85890cf60f7449e875d147e3efc2fb85f30c5a225c53b913514e1225e07588970ad93efe2c483dd127a3efc2d98a7a947f16a451f4fbf8cf60f7449e878b14fe29d407584d1283e15b2647cf390b6e29ec61f84751e7216c433e8f290b6e18cc2e486950f7a06cc8fb861b24521c049ef84df02d2017c10183c9110a0ce446483728a5f19dc495852f0ffd308630092809797179c7df905884030804501c481088915aea12878c8a6f241c80a853728221fea100c201170914de33b87ff0c9614da27cd0a5040908063ed820117ba50145cb44cf899e4722100cbdd07ba080423a87bd23ee1d7427e8f3903d224f427c856b0ae63c940d98a448ad711d43de91f70ad6243c79c858914052d2e9058a85a79e1da2501c4750f7a47dc3ae85ad03663c94267914f179516b653f91e714e915ae3198f390cee220c1028203019205a47db920b279e1da42d889d689f30f7449e81e91e7213e4476890f09163ce42d685b90b12280c4ce856b14fd280e79c85ad0b7216240d992451e4a133c8a78b47063a280a27cc5b90cee220c1028203019205a44ce9347036613e4792493d83d2067431890bc903717dca0e47db890220c23c6c1e90c660f743a78ff111da23bc300888312621f2ca0982028ad703ac2b546b382d20772100d43d040113f62408838840313f461087a5040213f4359936d07ba1e2c7278785188a0fd40c890aa8f0b1c747308c8f0e1a2d2a359c4fd196105de33c81e907ba1ebc22c91f923821d3c81087850f1a068c0d388eb11da23bc3ed902d110624c440d8203040a1f3437781770d6513f63119437127a2e12100c201170213f41008a8503221e943c590ab9b6a05c45414a85950a308c0ce817103d219e4338d04b2691080627e819104021e243d28db526d649f2100c671090250fc6138a5702e607a41f2819d269236ac43b8879080e3cd4441820d2156080407489e5017e16e4047814ea87f188c3c7943e89fb2f44a1b87a5288213f49b68bf089fb1e246748ceb0c4618f424081b310621ef430d81e9200e112c0b481dd0a0213f472e8e590a6214cc73183131ac551069b59436a80b0f74a025437a86e2e1c311943f83d226faa1ec481287150ee1ea83dd07ca292aa1cc699107150de3c78b86a86b1144242543388a21d3aa13c4ad284d163e290858ea84f188c33885d4a4db509c9368c26a28f1efc8a354318f7a11d48fb542f8dc61312a16c1b307ea0782a15c1b317dd501622a81a9280945164938931228947e622c87af204e12142fb91f911dd50a61fa91dca4e319dc938542786b649b43c78caea8470f740f78451284650962fb8ff0a84711440f783dd0e9e3fc4a0e88eea8430f7484a490d921a1f2a85fc451208642fc24247378e6e14aaa0fc911112e5076498919ea6ef4ddc3fd458f8b1e15a229dd4110a75506e3198fb6a7f34fe49d38c28a8332f743c58b8496bb0c6c5ae541789ca249a5f2c3e107b22f92a0ac633253e4f7a8e0c7af204d1f3e49889030f9e47042784f2180ce03ac2688f211fb542261f286310f5e1164844491588b22eb244bc90f122a405444b90a10c9e083294bc5b1252d504e0b487811f6d5046255878126b9503e2d88f38a81b1ecc1ea87caa8171b6438a54098a424c02a03c45908aa313aa02c6772739500e47f84b29907320c62c845918e1320e228845f190550060ab857702994ffe5d88451174d4ff616d8314a4171ad490553fb87ca3fba470c8e120854fe69d3878f19614fde37e8714a7eb0b147c782cca36f188c8db53f383660f1a9f8c3c7077e1ee41ab499b943e01a44cd51d38086474a9f7c4c7098a3d5401b86dd05994fb61f083d917e54fae1c793e9807e095a844c7cb12d23cd4816908922354f9e01f8f5ea7cb1adc35c87f2a7c73d549ae47758eea1e8c35a87c0a7c309a4135805d0e094f7e3198fb721224d1a264c507208e13229eed0bb18e5136626c8f9aa7b740b48c44ef3859a0b1437f8ef2a2bf14148af509b8c46426a2b8c5710ccd4f661f38a26a7af1b9412b53d58db6482c38b53d38e822dca9e8c60b0c1a0f0a132c60d0c1609941e253cf8d6e1afc3d147538ea64aa27e7c19d07c21ebc7e753cd809e024a9e5d3cb1c991e8635b86bf0f414ed63d993b4a67b1f643e98b3a860b1ba4182933ca79736cc0e18d22a74b0b1c9d282cca7931f643e98c749bbb0d746ee46078c0e199a9e3c779275d4f1637086e30bd91d4e35c86bf0ea548563479214966b406c59a41558f164eca04ec461013903de07b8154a7871ba412b53c197b6117c5d353bf839a13bc72453bd8e1a19c42568eae84cb099400c53bb8dd63db28e1d1c305994ee678790428ac3182c2b051c3a38602528c5c45f23154ede35a8270a76b1ebc62953b38c521a7449c8931205246829d8c0f90441135628c84d50a2d47ee3d991faa75f1ba43d147eba5ca1fac3a953ad80ce46329d5c7410ff54ea63a08e62a74f1e243c58c20a74b014c13853a38f1e176227bc7c309ed4e8682381dc87830f042fa539f87ba0f94527539d890a3fc4476864f202a42829cdd0bf090d) (ReplayFast.packedGroup 6 0x1a63cc877e808b13f445d80450cf64db40f4852f0c7601a44ab867f25d21aac2d481230c461e24803816914ba27ac61990ab1881048e31d867f0d5616a4974867b26da07a40918c4513d630cc620818920b6114407587812135255e0f4852f0c7601a44ab86230f12401c0b48a5d0c461e240f4900702d24db44dd937f0cf64db46198b2d07c642fa4ddc623187630cc9bc8c3e92af4db4297806912ae288c62249578a5e01a4091d11d17a1011602287890c4614bc034848103d24db48038169138620c43f6863b0cfe1aac2d4858925d244d452e8789261210cc4dd938d03be076c0d681b10246021c53b801882472cb46208c3b13d6255c09149bb89020fec1c68337272a255c9cb89ba938701a4297804503d24db43c490010c76188c803816914ba270c4f485cf200218ec52e93811d5e076c0468081098e10cc61f8b651c9a395c1f184ad16512d963a08b649d5f4e043c486730c760f2c7db808d21c2145494184ab0e123aba4e1c789200218ec311900702d229744e181db1ff227a621980e313d13fe631d8a5d027a3fe2800c4330ead3fe621989e996ca30fc3a080cd1ac1270e31d816914ba0fec7db85b9071a10cc0718d6313d2270a7dbc71d071a39842198b450eae4ea487b4a5d87de4002022cfb700d214bc98484810b923ce433e818914ba20c49a387ed0a7a199c79c8189268e152431d867d20b20e3402281b103bd3ede297806926da2f548618b9294bb14bc0348a2383123ce433e863b268e416437384c9071a076a486c31b090d22ee40a87da8bb73cd47fc452f8a5e12042ed88308f8b0fb481545db8bb622ea2fcc0c70409176e2ed83e51fde18c479c85a90b6e1624319867f226a01a498485f902d23edc51187c518ce317448689f094474db44f58c3b121a31023e2c38d14b9176e79c85a90b6e44d4034936d14460f2c84b867b03d23ce42c48633132e433c3c087c50f864d747db84ab02d2176c442890314ea29fc26884f098a3114462850cf94fe29a4855c0eb08a2426e82192350421425e2d485b70c6619fc9848a3714bb1fb42e487bd205611d41a491f7037a0efc791842b0866377c022c1f91f22060c26190470089288e3198a2314ba1e047db81690bb6220c476943514d1297633d90bf14d1288e9b68f39226a16a452e87bd0fda11d48fb83490eba288c0cc8f2507921c0402f84de94474db479c8a5d0b6e267479c85a90b6e162433f8a23063a122c4758f3521b6471453f4a238c66172498484331bbe288c1f68d57018e2892297c52f0fb541ae02c80fe9f9b12fc823929f008b4ac40224895912a083a297c52f117729140f487f7a12e2f423f5c58b23cd14de0be88bb068914be5e290450fee3ce42c4867d26da07a4034852f089a114452286310bf214dc9be8ba90cfa18cc0b485e7095605ac79c85890cf61fac4f58c41019243f429091ab0a711fae31981691f6e1e7c1ad87bd06921fac1c683971c9a37c471b87411e863f341a04537948a18c42fc8f390b1214bc228844d26da14dc03447f78fee41161f28a448fef3ce42dc858926da01a4297844d08a2291431885f90a6f1fdc29b87bd186514de33e863302d2179c7aa8fb70f3e505479c858906b61fac29b8d571be23b541c180cd1e864c7471b47f78cfa18cc0b494151f6e1fdc1c68d57086603345b247f78c663edc3cf8f390b121ef43f585371daa1d042198b588bf343ac82485da8a6f18cc1c68fb68a5f19ec0f4868f1fe212142fc88eb11da23bc44190150a6e24c410285f30fee14ba49ec62908b21ebc0ce939120d624d449e8efc9f7f18a42b545db83d2176a790c67321353a0e38685f480d301a43ed4cb18ce6410a5a2cc890e1a2d1264dc3e51501036e06d8156991f05a49234c518fb24e6c3fe47ab8cfe16a49ba87aa93c32c5c4f0939f0c6e4e0a5a7cf2f14ef3e448744a7187ca28d2520c5a90d5528fe2dc8f3893a313049ae406980d22e1249ec6430d39176e33d82028ad719b434e42018cda0802034c06909f90806314926080d301a42b582010bb618ec65092e90cfe1aac2d48c73140e32a40f78451286603ac90788ea909f24c42fa421388aa2e62034c56b07ba08042ed863b178e44d4974867f0d5616242d48c95140e32a4075821318a201a42e487a527f233a2109c0eb0c5a1ecc22a81a91126084a034cc950d2a11d43de81b323ee186c7b3870109be367482283f51a1e01a45a745db8ad60f741008ca1226a24f479c87a5250a32c45458c9502ea43ac43c884f1e2a25d49fc8e5d0bb6139c2fa493d8b1216dc2d48a0715163254654890d833a3c822b5c78b284615ac5d44897a19e25d23c2c78b07ba121447789310be64e743218ff08be717dc8cf456b87ba08049b5893d26da15ac3d28a410f160f7472785f30f0a44d464d45f387ea2e4a2b5c67b03d20f742b581e926da3ce42f988970b6630fc33d878b07ba1a543de81b3248a3e6c28090e102d2080c4428883119224c447683750bea122c1468b44912f07a49b683dd0f1624f433d8c8f089a17cc4e88f390b1218cc2e488970b5230fc34a87bd036647dc2b9861a912f172433d936d03d21e2c1ee8a3f112e18b461d48978cf64db43c583dd1876310407584d1112e1d748fb87ad0f9625a44b590db202a15a432590a0912f03ac3c583dd112e15b4300890c93a3)) (q (ReplayFast.packedGroup 6 0x2eec31b86b31879310e9b681e908b2501c5fa866f127e491ca1f8935126e25040b48c491e6a220c47986370916077486790528f3b1e3424484e5270650a431d879c987b40846308484973f4db45cf8b96981f0f2c1ee91dd191e2fba5cfc4e52156209c3c68489270650a43cec63702d2491c5cf478d8f1a01e424484e501160fec3ce938102d242ac83d81e90c5a491c6078c4b25d230fc6228679200a175a607c20b086a0fec607479d8c5a1a3c0d487b307aa3bac68e8ce5228a22423c6c4e5215612249c08169248e209c5eb44e5a08a42ac61e8c4300f2313c316879d09ca2954546943f0f5e40843c68a8289cb07a431684e5150205c4615479d989e29140f4862d09ca2a040b481730f3a32ca627c45917bd310e8558827187b30f45eb4c4187ca28da61ec079215641143168c3d248e05c45224c3d92ae2e145dec43517511926766814c8823010420844e5833a18b434787af08b24e445de896910ee192432784e50f9930861788e32981f4e0c30581b323ba0e0498744e59fb646242729212891312245864bcf82d2413248ac5e721224162244c0790c5a1c341f181e9184211648558bcf00f21c34270871d106e1a04244863b0d564ba448a8c0f1c62050c6af8bff019a328a48acbcf122930866108484922b114448a4c33a40623c2610cff1184223ba4c3c7af130d2fe62288bf8979f01e438684e121561c745e78c0f1c6210dc1974c3187c64322607c31917ff10dc5ac4bcf80f242ac4138bd707c618b44ab8ba890f700fc1284489948a01e443d848903d22ef4587448987ca01e427090ab0e3a21ec386848900d6392c7808407086a2eb25dec3e5033a18b434787af2722116477e896910ee446c32387cd1fb6505c448487ba156209c5eb8b0d0cde01e443d8a4480f342ac03c86811e522efa5ddd36d189d0d360bf834c80f301e45eb4b9f979e50fc5c14b8f829a055c2d78106962f310ca1f8bee927b02dc0a64079927a01e45cf893f161324d479a8eeb172d053e3de85cd02be058489c919e80f32ef403c8b09215610d40a74b09992240cc5bd4079927a2c5c03c8081029e42ac5c790c3161206cc3de847523ee1a543f385c90d0a18dc30d8f910e02137c2bc8666962f2e3c5dd8b09127a06cc31b8b16977724f41f78c32971f24fc49a8f351dd62e3a584cbbb287e2dea4f0c6850b921f9c40484231f4a41422b4c14d02ae03a42c48568829f24f44f08c0f17fe07bc04690ab029e4db461883cb1612424c0ed907b033205a462190130cea3f9a618d36d08a207bc31e8ff1090a066447688ef03ba220c4988169209a17cc33a86790f02310c82b8c3c829f2ffc22881ef0c7a02340d987c903ba2c240b4848511d623b479a8883042241340ff80e90cf202fc0a785b519392ffe31e808d186206cc3e48c4103ba2c245ff8c8318e205a43a787af20423186476888321b130c69b68c3098831a540f4863d011a42ac0d987bd0f9207745848bff02d250fc63486851d8e48a47cd8f9f2116322c4768883040619e46208c6099174ffc2424c0f927a27840468629181e255c1e58c33a3aa491a607cb9f127e24d479a8eeb18652fe622a8c32973f18f404681b3162f323c0ee4b0987960f541ee942b212528f60cc915293c324f40848b09147a0f541ee83e3181e2fe458b8be7285227840b48c0d16ff19a488a8ee6961328f45de893d07c6491c0b49381161128f65cf8b7f192524f6855893d0d023ca451e893d21561a0479491e5104e407464551e5a1560f94318893d0d023ca44138c9103d22a040b481730f3a2eea648c45917811e36320878c99170f943188c1502e250fc0f490eb192221e479c88830b6e080c33c8c8a8f3b1e74a0d51e18f02506a49ec93d17ad472e0f48ff0a2871e548ec4f7d84fe4bfa49ec93d14892e9622a8a3696ff18a44ab493da3c20f9449e8ba51efa2dfc0ce924317112dfe855893f07ca06745bf9243247e2e025bfc62907ca067449c9029039a018c8758169126224d486d87e70d0a18d47ee90590f021f2c2fa87ad0bfa1c248a1924321da11344128b7d23962dfa7bed1e1215624fc1f28629127240a487581691efa0f940ce923f17a12e961f28fef174a0f940ce924316ed2e961f28fef127e0f940ce8629215624e481490eb02d23df491f8ba481b716d406d5053862e414a8f0cbbd147a47849cf819d24862dea8f0ca3d215610d41f28fef173d47560b481daa3931e2c49891faa38b24dc8e0c88323e131062938c40a3571b7438b519f8f7a11d48fb83c91e4610aa87ac90521e9453e7638018a1d31b8c3709050a1c31e2c8fd50cf81d2475285fc039031d42ae0228bb2a137412487550738cf61d043ef90a50ffd16ae2d59072a12f1e042f550778d761d52633cc5d0b22319a7fccff912e53a0e1ef8e829def1cb477b50018e7612ac9bb4ff9a09e3efa7dbc73b26a60ba41778e9a9e07130c2ac420d833a3c0c1064eaf8f1244a2620c5b5096e156261dd0772462262a5b2c04f00312cb6311923c965318b48f0486d890e21b41024a77833a06a452f4a23804209321a6c1f7069927ae8f2855893d3021c0c281da938715248f54045808a2f724ddc5b71e711f7e33c80cd0409103e4238415081e230c3ef834492af11447c447998ce61e24821477f92621e042f9452f8e164582091c4c10bd9) (ReplayFast.packedGroup 6 0x14cc367871d0e2e138436f84b11bd224041788861019d4be62538334a59f0afc1568e02971f142c5c7529985ce3d0a8f5cd3d0b5e35524dac5351369477e1848336a223004c00780969f8b004c00780929f3f056c0be4ec78ee60d1264fc6d506de3f1261fc6cb04992fc61d1938c97df09dc1264ba58376422c3328224971f1b7438d4ad1809e4932559c1af03c64d8409881f10439195e2d8865692c7076c2648f38909f0c3499f45af82b6174c3b9817d12c61e4a246c17d174a12d2100c015002e0402068c49d01a1055e0af81fa81a30ca4119808d1e3206b40d88ecd23d6076c0688b8f001e10e40ca40d1887a034206dc6790cf6327a068c233011a3b1c0ab80bf1d9a01fc0b480db01a230fc51f8bd681ef18a488840d78f161ecc10040d181b602341198ec702ae3b3431e807f0312035c0688f9f0362424c1f983cb02d202fc51f85890a3603dc3148bf081ef2f6438480f717de07a433d878b040e213c44240f7885e4e5a06dc08d04660ca476381571d9a03dc31e807f0312035c0688f9f0362424c1fe83f3147e172406d848d15a22adc559858d156103de2d780f695a32bd45778afb0c524adc49c893115a243845644c3f8cde4be444189370d3d123634b80f527c24e2a0abc233011a0ca40a681570b1216e421e939507f20ff494c848d226218f41fc842f07e603a49678c3f23be2f5a61fc199035207740b48c3f17294a66046863d097e48a40c385eb27aa4a628efc1e90c5219bc8ef5395887a0234119832902ae16e42c4814d01d23c640ed91eb033206cc0b48189085e4b3c9cd9394a73b1e2c100539ba72e30fe3148c3ea72f2e9c5c1901b17b14e565ca862922f54b3e55587b3156e2aec5548aad07a24542841c233011a420a907c22f1e51048696781209ffb3ff4a0d5205a40a483a9c6c8a510fe4c2c3588344a5d71b24276807525d612c29bbc7af0f662fd2044d377102a02249c653919e2244ca8f6ce451c32102c71b4089a722182c11481af08e2087c9c3939107960fdc238867b045206bc10f81e71fc206d431487ad0d3a24dc49c88831262080c3e6816926d647b403f808900314e464148c29102a4e349c893a722514e4611481af08e2087c33288250cc2196c7f081b50d2e18dc98e861b1f3e3d9a9c6cb8310562e229c3c1e303be013c01992dea6f300d412bc6df04ad4dde4148b86a6eb47740458f7f05894dce2e685c903294dae58f870d18214d662ac855f20c620944175349845240fc0f981f1035e11b4111906f07e64fc402c801923d2076c1e1808706ae1af47b9531d8c6e061c9d0530f81b2055a984c1ef0352116c10a52ff8cee03248b9924aa5bb0e6c9f452c9808e00740858070a55f1b1437a84ef0e1d4a1615e81d901254a060c1941aa4f3434c0bd8923111607fa930c00f0201430695792dd0372089227ac62f0bfe070427a504f8c6e43027e6c6351f9916562ca904ea483430c11d523d8c620f943e552358cf6220c80a913323c2410a918c88112f644cc8ad91e182d247822c2c5810b0a137407f4fc19f823cea90bc0a1019d484e73b8e890502399a907cded1be20a5c6fc4dbd9b7a0d9c7465205a40a0a341448e4aa40b38c41488e28a40737fc6d085d31be947e638292168e6b1cd416a51eb835e08a478c50718b4e41c28f3c66b0b361a7a8f2c68b0cd647ba7f6cfed26dd47660af818ca3ab17242e587a8a2db08ac0d7916d238947462408078a39b4b24200508b8f7a209232bc0f9211608bc32b865b0b06185c10e51c5835e08ac1114f618022003c21082f71ec1468600e86c50a6a466627684b084e31af41385189894238a24dfc1ed137d225622a81a903d22252865d0cb03e24d828a9c72d1f6145463149150a28b05cc540513984664e0a88dc19d245d41068e390411f7d445602982a704d943e6337869ca19f038c84250c9837a0f0a855c1ef08a20842854c49d080142461ed8feea11708bc9b9416783ee059a310c7b923b1175e31085d680ff18f403f491387b2244a6efc5c91bbd414e31891a09127164c449504f8b3a3232822c66d277215aa810c66d196540160f7902d1e6a1f749ac4efd83523bf24dbc9b700ce2cfa801c6df1db53fc620c83c682473da409182589fcf1f443fe4c778b9a172c1aa4489891231da77ec7b51df919a6314866897cb2f9452683d114b532461fd8c909f3719b48514f1b8abe156c29185c080fb01f4a164167869e059a787c5230b0919a633493a29e0306749a44cb39e1e1ffa3c2c4510f092e9643988fc9497292c5d287849923024478d4c8b80c60782641c693215131c686d8f350c9e192c8e64c538986179a627c59d275a400a625c78b16ed31267ee905702d249e2622c8f91295310e260855a987f19bc8e2869a981f430c41b4bf18cde481497c4bbb8f1e188c8fd896b1e2a434a4f4c3fb13d1136e26d861a973f49047734b178c2e4e1c020851491e3182c8e8479d82e61762389c19d0e251e3605f85688e270f8487c407980f22eca388c7812439023e34385b5011e415c25b87950a2e1c448cc87128d6741642f686351ea9164626185ec89cb19a40ba878f276512262c88c7c82ef0084368824c80f31e34272848900f218b49b68b9f0f3a1acc9748c3f18a605dc5f846b3a6da022c0f48c0f18863fc424281990c0223c4827893f162e)))) (q (q (q (ReplayFast.packedGroup 6 0x46408b848b21aa071283bd10f03fd40d696a9190a03f18d42f544f58b2646120e3d18d02d207140e387c309e93fce34286669fcb42944a24fd983ea06bc113821e9f9706bc11393629f8708dc31d83f9031213ec0ed4fa3806a076a090c1210d3d1cc6398852a8977198c32d85b5097603642ac40df8a92037a3b5c5770ed51ce60d787389f331ba496e4f958c36140c0f14f798d9246627a1c009000a0e8c1a286b104c53c7634184b70aad3c3e0488f188d3b445c34e4ef98f1e0f848db4ac7a06a41b24d4c1692835237e293810091a32b0c2568ac69127172c1ab481b8e3a0afc16081da842b224c10a4643808a26a2209c7d90f160f7419d87b30826190c850924f12f617dc8bb44138f66104c468881b11bd39ae0228a9a9c830c645864e39808a26aa708c0b7020138266a9810b1a312fe65fc8aab089e2ab2702c90110b201ba6d7c695269936b63de861a9b3706c47f24ceb99d637b268dc2e91cd5344635a907699d738541728d528a031e848c040558a02015426f4a238daa288a674cb9d155e116c5c6475b8a9e1d6a2b8c21b0ae1180e445860299c718ec11a938299c304fc094821c99bf03e496d4cdd8f12456c66bd0111e41335615a9008998f0f347f9488d8cea2232662c22722592fb610c933a94e70ab499244038562100a520c3031da122a645493e093f706bc1159362936f19fc520499b8fba117419d93852219251e3ec8ef891c30f3424248c58b523c3a430c57d10491ce6115863b0e7247122bac22b0c7606ec34887bd08f224cc89e91c51fc21984355861b0aea4372424c7c507691fe63da845718791ce69c3821e8e371ecc8a846fb8fb2238230ac7d9067623822d0c1a107b2072227fc3d3203d13ee33e904727bd0ede2c692b723ca24d21dad08b0f7a4bd41e443b3a78a17b482c85530c6a46d21d8c6ff1ee50bd62e5865d0cbe1ce2032c2f5136e01ac03289fa85eb266c53941638dba132a07bc53109d212c203fd2cf076e03dc30a82f50b421bec0b186ff07620d6c135826d075e37bc1b784991c86101c36d807f0e350ec637f826b10923ef437f83af076a338c6f78d9b07663f2c01586d11c7638e4298826d0026014c68d84e9022212c447f88fb1142245c7a1929909fe0b7470b8f3b1c81058e37d85a11c0a18546f48cd519ae1c7427088611c2623143fc8e090dba13ec38b83b102c61af41bb8354918b0b741738e0109320ddc210844090c31c7436d914d06fa1de438b86fd0c6a1e9a3fcc6d10056218497c46fb8df61fe2424c6ff1f2a338237dc6ff1f863e5471f45a19b52368c1d7933885eb4b3c1db80f70c2a0bd46d08da30b423f0c6d945a1998a331c37f8bed0da209b40298d1100420ecc7e58daf1b5a13a429884b111fe228438b86db1b6a0d9466e824e85eb4b3c1db80f70c2a1bec17a86ff1f2513fe2b285a085eb21247de86ff02b6251c17a8ce91bfe367c6758bed1f9600ac3688e5907663974298931b1a4a011c27484b111ee23fc43f883b1142027c0538f431c4a0b74169826b08120e7c7ab43b389fe1c7217ac94710923ef437f815b0d9a09ac13683b3073e0ed4006801300a63b1c461887f11fe226446282f51e860b7416b86b70e2d0bd66698cd11a263f2c00f92031bea12d43be852d1a9a0bd407248c58ee6251c0ad8cdf2532231266fcdeb1e86337616e8c1f89320cba5f6c60d076a01725c7c14301c523166c98df31bd61c8c462494786c60d9c6ff484987d61bfc36186dd0db61b6472b8e63109237ea462c0a708160b447bc834690930dbc2e9802d02b609ac136839f00a63b1c69188c310fe23fc424889909663e7c0358c9e91530ed47ec46fba59e03dc37d87f99c1e0c2436c8f990d76202c3aa46fb81ee4b3c1db84990c2a37a41b183390df6384c36d838d07fe101c1cf81bf03660f243fc92991e863804178841b1f46353a3fcc3630056056c44c889f10fe21cc1a288a91f3d1bee96780f70c2a37a401586fb1c221b4424c836302b61dcc3fc8899113e228c43f88731d8e0e7c20281bf1f3e174c70486dd0e421c5c37689468ff318546f4849906c63d0c16e832e8df71be45c746158dbe100e181838904a503de9678e0301ee1b7c1f5c6ff0e2d017678e826f00ba186a07bcda71bda380c37f83b7259e03dc1f5826f080a01fc38e43eb8dfe337c66e840281ef369c6f68e030dfe337c66e83b7259e0fac07b8403873e0ed41d78fcb1c4e38b42018f931c69100e36b815b06c600ac2e987731d8e230c462887f11fe213444c8f8109661e4c12784e10e821c6c36c8e3281ef369c01586ff19be33741e587091e3a4c8413784031a32005402e81bf00fe186c7e5871b0c7618dc71686b90d861b6c36c83551c6a38cc713836f0ba616bc60f8bed181a1fe43d984e901ed0fae9678e030dfe0fac13543b7a59e1bec30a83b704d5218645085d3280518569678da31c06218430a52f986de3d0a30acd15003e1bec7cc8e0f0c2a182c38e871709c21b0c36f86dd0db637a470485151c260dbc2e984b311fe22847a182dd05e2353c0a18e0b89320cda5c7cf991c1e1c7438b84e10d861b7c36e86db1bd23824709836f0ba612cc47f88a11e864a6416e82f11c021c1c6a74861a59e1bec7018da3171e382401692f90df62e3c7048f991c1e0424097813b029236546a78e0b0142) (ReplayFast.packedGroup 6 0x8417382f11aa20bb470a86d105ba0d6c0bb8899113e228446c896111fe03dc70f8143088612c47bc84e11c421abc6d2803907320e048ae8e17068625941548e0113c30e8c1f484810665259625083368d5f0d6c7c08e250db60e0c70b815b17e238042efc2a920f1110e16e80cb8a5a038a03fc73b048a06b472f82e70da20bb4065835b071a0e2c1bb915d21ca01fc70b8c9f0ba61dcc44f88a112c223fc3c987411f01032e17682e71c2a126416e80cb068f0afc19740cb8e7609140d68e5f00420b9c1788d5105da38543688a79052613b41a3915d080a110c29680ca888713b414980210da212c447f895311422534511870f0d5e1e2c3a14405821204a40a18d971c3e011c97680f6868f0bb41738e1509320b747a441ad85ba1cec17682e705e235444b28443037e38540d690e50386386424c834722ba0dbc64f8899114621fc49785df06ee385c0ad8ec7073e101415f82a514f238049578e1f02860cca2efcc9f113221fc1b782e705e2354401e8cdb0e76339c16e844b088210243f385dd1c2e108c4068faa8bbb056c99b4347871a3d220d6c2dd0e76339c17682e705e235444b28443037e00f401080631c2a336c36882450bba093444c889f12c2177c70783431c4a0e640d6434390fe06fc4f083811c2e1dcc1a185cf031e005c0ac815f02ba0374763834719c20e7c1d084091c36123c23d43438ee61e4c1ec87f5068612848ac49e1837e06340ac81611c2e0f6476345df807a12641c5844b088206448ec905f0fce177c7d2496584e60a4c13c8e211c021b741f5444385ce0bc46a8803d0042018c1768e150da21cec16e84431b4a4cec2ee824d1142215c985806c8bbb00f466d8ce705ba0d6c0d6915d06d60d9470c8e17093205842258441032a1a143f385dd1dbe278407241ad807a25942f184110aa2150c0ca8191035a057c78c866709322014225444385ce0bc46a882ed1c2a336c368873b19ce0b749a6835b06c60dbc9558e171c4a12643738443007a112c2208d2908463eaa221c805084a110a9a6c03d00420b749a6824c80ff0a4c14782791c4201fc70c534d9142215c985806d2677042401e80e323fa15246cb81111c3d4c2e0238d971f9302ac7e452ab848a4aaa97cc07300ea011c08491fd1b2d4b3e3e18a78a557383c0e1836902d2018c0ed8a549cbf395c6fa4e0f9be20b9c70c4d2385ba4b2c7b586e91ed23db4139801b008600d495591b71a46335414e82b1259e388c6d992f91cbe4f2c70780a50dea01240398851114a20ec985815b073e3d7471f52cf85d2369470e8e211c32380427691a103860124960c90110b201ca955c27305ba34f48da8d611ab6343466a829d05621b3c6af8d4f1aae13b437a804903864aac039515d9c4a0b9c7314ce799b20b9c6734e579cae0b9c70e50e5a582369253cce2105ce397a065c0cb05ba439417382dd01c629e46b050e581c63542065c2dd01964b3c17290e48197032c93882dd22ba348c01a932f05663b448f28f45072a0dfc1c491e305d2389470e8da51c2e3864014c5d3005220f43be4d239a460ba468b4d27806a349a967cdeb05ba0ba499d40cb85ba032c96782e905ca4cee53c8dfaa59f032c16e8deb21cb0bc453c8e22a03f108c7eb40cba2ba032a53cc80b0ead032e80f91d300c64cec87283950712076c96782e91cc64f2c72b8db30ba6274c0658a78a59f018c0ed8e231b4a389470c8e1d03864ace29a85d314f14396938901f2676018c16e8cd5269a1bac96792b30562126420390e50c7a4d841748da51c4a388470e85d30a6a13b464353619cc6395c97c8db30ba6321c06589d2a69b0b7466a840325654cee1cb933990121e9280fd27105ba407c1cb8809264b128422552f99cbe13b472b501fa4e2407c967c2dd259e00fc7bf83950dbe1b9412882b123c54b3e01f82dd05d238947bf83950dbe094471082b125b9407e93882dd0d661a14967901f0942112c1c492b3a3c60ba49598e24a5bb1f0c70c51e39cc6478c72f501f856a1c747a2901ea59f1acc3428756a567204c70c5299a532354416f8d4ca5330bac1708deaa4e349c48aec80b05ba1d5a409c7c31c41133694c927105ba385426688130ead1d663e18e28899b354c1728ded0dca0b74266880f256e1afc3ac44cd85ba1b947bf8da7259e3d7c1bf83891c4e38a495984cd22ba3d52959ce351b4e009471685ed25654b3e71a9167008638b42e980c713a54ade1cb87a2a567174c41e89d301963e0294cc2dd01c549c616e91b701c646d28f2c3971ed146de8db82ef05d238528dbce2305c238ca8dacd531ac20b8c6a85199846a01e21edc3db248546467a285eaa31b08bc81249138342244a809c66f03da031c962869e8bf7262c44787dd0bf6404a3b2c6d709661d944a751859c0637b413c8d18a2ef01640805117a22e175a8b3c04325651dee3bd83569c5712847155151926619948d6514d848609040d79192a0ff0fcc3de83c68f1b1344290878d1e191ed6195808b029908560d487b508c208523f1c3d520fd0d2e3f1834a824319bc063831b0241445e48d90db0fd5218677884770fda186443082208a77221c4458909130a1ffc3fd864b0a75443e3ef864f24e1055633d817102a91e7633a879ca1ab247c3279166a14b05c41ed90a503fe2214441902911da071408d848aa14b)) (q (ReplayFast.packedGroup 6 0x38641968e1d0d9e048c03f8deb0e760b741c48d2304de0adc15882b91a2e46dc71083bb236a14441de426f9c4a0e2436784e104a23dd4129800d002200fc01a8d510d6a1ae436f8da51a2e14d471085d30bc623dc452887f181a389434382871c0209bc1cf83af2646385a343cb1920ae2c6a285c32d1c3a1b3c09184e100fe37ac39d82dd0a161a1c6918cd510263892288c94b1b4a00ec288468780fe37ac1968e1d0d9e048c270850b0e760b748db91b5007647947128f6d0dbe204a2f1c02d1f39142e2f18395005a3692196c12309c201fc6f582dd0dd6010c7a2825904e60d6c2858e19065a345c99782a11c42380436286f50e1e25248f2837f114a21fc7128e170ee63d32196c50b1c3201fc6f5804305ba0cb48f28e248a1701fc6f5804305ba1bac1c48258865b01fc6f582dd1e8a142c03f8deb00860b74375825906b63d14139812309c201241968da5003e070c03988510bc20dfc70b45e182b62fc2196c07f1bd60b743758f7e824701fc6f5832d1a2e048c2f08273056a0a741588e211c0238644088e1d00860b7437582590d0e0d6c02186eb0996173c20883851b4a385c00f81c302b63e7c5f888709023048c03f8deb0bc20ad4710832d0d8a0ac439d8d1709da008c70c85e31a461a1e3e18e248a2323e428845e3872a0e5c2f18da48bc3048c1968d1700fe37ac16e8f451c3a008c3438e210dbe335499f82551aa200fc1cb85351b4a38942f08f808d0f01fc6f582dd0d0e1abe01f839504a11a1e1968d1700fe37ac16e8f451c3a13b401181231b4a1a1c6a88535234223dc45286af0022178496582531c4a1ae42e9881114f230361b38e1706aa0e7c1d78e0100921bd4143826294f33034604868322cd20466d28d171c32076c0e1836d149d17861cb85e08d5f3d1470e825123ca178671285d30bc11a1e7a28e1d0d9e00ec18282510bc738942e98f9d0bc30dfc1c48e17107a3862091c32d1a2e01fc6f5873b05ba46dc70a91b50076048c4278f4504a2388470e8395071213b414c8da51c32076c0e18a1a82470b7403f8deb0e7646dc8da803b23ca3894366832d1a2e048c7bf83950dbe1bac7108e1d0a2223fc4a683bd25b9144601184ed09663de42e7852d032a005c7e8412384e60b7403f8deb0e7646dc8da803b23ca38941968d171b4a007c1dd8e1d1eaa3d442a885cf02460d6c1bf83891c2e38640ad81c302fa21c45f8850b9c020a8c40943bb803e09cc16e807f1bd61cec8db91b50076479471286cd0ba60eec47f8901129a21641de8e19038620f497c8e1709da0dfc71085038dbe3db21dec273053e0ae47008e210dea13b438743bb803e0b7403f8deb0e7646dc8da803b23ca38943668f9d1f0213b43a08e210dbe0ae412c8e1906b60dfc0e185af1c2d0cb603f8deb05ba00d49978e2123ca389419682b725b90d0e09291fc865b0b7401a91e51c4a4cbc710825107124b72056c13b0d5d01fe16e82ed05ce0bc470a8d5100fe345c09d80ad0932074615e832c835b012c97b40ad85da0b9c70a82f11aa201fc68b813b00621cec12282dd1c1e06b4056802f0056395c6d2839901ba457496782c10a164442056c1ad06b6091470782ed05ce38541788d5100fe345c09d803119b61b4439d8ce705ba0d0c6d2838101c6037429380ad0776388416091111f8a142c288850f0a06178c0e8861b0aae23fc32c868711422fbc7009321077a10ac221c4a1088d0eee39d81ad05ce0d0c6d2839922ba09143e18e0e868706b41ad82451c1e0b9c03f8d1705e235441768e150da21cec16e81690886226445188a5125e178453c8291077613841a1870e877704ec01888110776206e04a801301b90eee1538e01027600c406e80ad0156365c025851d073e0e8c1d38e171c36106424783bb043a11ea408c13b00621abe88880dc8bc31b4417382ed1c2a0bc46a8807f1a2e091470781ad06b6110c45088ff02761cec16085e11036178e173807f1a2e1b44122873b09c2142c2878e5f1c3e14c425845e180620b7404d8fc509c2142c0708e5f0a5a12c2221c13b006209345f7827305223804710932100a644fc0d980970a22077a202c805102248420d6c245035a383a1a1c6ed0dea445470041ad8e761b4417382ed1c2a0bc46a8807f1a2e06b41a1813b0062336c67382dd01c6037420285511dbe200c992440585ce0bc46a882dd05da385403f8d170276038c01880dd0a4e1cec2ab868726490d0e872802b027600c466d8ce7048a0b741a1915d01c6037429685490a9a005c76f8e5f0ba63e0441e8e17084a3c1a1a1c13b006243941b4802b19b6339c16e80e301ba153476f8777100a112c22487a3091e102421286db1c36385c53c83a105224ccc7ab41ad85da0b9c70a82f11aa201fc68b813b0062336c39d8ce705ba038c06e8017032a063434186371dbe06b42a49051100a4c920d6c2e705e2354403f8d1700620b741768e1502761cec06e80e30d06149c2ab8f1d0bc644448ae82c1259d01fe17382f11aa20bb470a86d10e76091416e8063004206b472f807f1c1e0a3c1a192ab1b4a00e42218e1f01ee13a447f84051142038c06e824d002e149c1b581950aae178471244438072050c07180dd0a5a153400b8195031a173c31b84b503c6414447f81b311423ea4126835d1c2d0d0e122807f1c1e0a3c39d81ad1cbe) (ReplayFast.packedGroup 6 0x364c7de8de905062fc2037c2e91a9a0b8c6f684ab05ba480c13784ab24060d6c6d081c305d235341718ded00460b7447e890110e621640be800715060c14159400b815a01fc0708df91c1e048c1748d4d05c637b401682dd02c20e041cc8dff06b60b741718ded05d2353401c8fc91b26011c0058cd319a2008c3678def0582038c06e852d016201bc2a68edf068612d42e7818f037e259413982a91bd20e8c12e88a7115622f446c8d2f07d21024240832c86871dcc47b887f261a37cc247841f065b200c223406f808e008c36784ab0e7637dc2ab84e9022203dc3418901031e21640df806e8583008c3678109028637dc27480f71202216403783e700e1058601c8fc91b26011c0058cd300461b3c255872302c206fc0ca85cf0c6e09bc47b8901115e2164160868520a220146ef83058212050c03784e91bed0b066c980a7095e1122137c0230d9e03dc2cf84b482b3029c023883a8017008c367801702b2037409481431b2637dc0538047001603da0b0c0390046064482f818d0b9e14b400b8159096a037448081291b26029c8ff40e1805a008c03180ad0d9e048c17482e305ba03847188d5f1c9600ec8f28e6104de3dfc1ca86b91eea09cc14e8e0d02c238f41b083a30582064482f818d0b9e14b40ac84b5271a23da160ce0d1c9638f41d18e6106c2018c255935b26be2f9c2748e5b0286038c06e854d002e032c0ca416182c23b6479f818d083223c49f9426f85ba00ec8f28e611c96008c03184ab1b62076c0e1836d0ba6074471e837f14a217b42508f4e83a3174c36781d081c300b401186cf02460ba4171873b05ba1b7c7bf826f236a355c69e8cd503860d6c1cb837f1ac635542e991eb02b60382137c2dd0dbe3dfc01186cf00764cfc7b691e5056a0d6c1bf8e291b4e38d471381c30ba607460ad85af01c31d04246402d815a048c17482e300fe0b7407081d1005a3464686934f1a4100b616e932f006a38c46af8e4b23ca290409d8e61072a0dfc6d8802d1c79074603f8d1300fe02b46fc82dd02460b8c6f682e91a9a0b0409d896481c309bc6f68d4d1a26126415e9344815b048c17482e300fe0b7407084ed09ce02b40e8826f871209bc7ba8251006a3432137c2b1056e34620e8cded1a9a344c24c826f03a1032e31b9050815b01fc09180ad01c2139c27682e91a9a0b741718ded04de1442056c0e109da048c171873b015a348c0658759019629043e18d1c856717b434180e2819738d45208d24815b038427684e102460ba417182dd072e032c71a8d25015a358a065c0e109da138409182e905c60b743e18d1d1c52355c056c2b3006a02b2016c5d3005a1b3c16e883d019612d2137c13b0286347a070c12305d20b8c03f82dd065a03846f68d5300763dd48f283890d0d0386196812301c20ba416e8305068609445208253001a343435a826d04de353a1a1c3970712358c3e18d56860b1c2436784ab1eea0c141ca837f07121d7c09d81290286076c1a185170776029c68e8e491b5638dc011804707791d7e16e8964877b03dc0ad800a87771f0c6da8d2503860a6c50d43439b3e1f0c6ce40e1865a048c174807f05ba35341a18de907761c24070826d0e060ef2070c4ab001a004c02980e1028637dc28b853117710ef63af8dfd077a14c4408cdf702860cc21dec6cf077a12c23afc0231a2604ec07143bd8dde1c8c47b88ff125a254c3af8743102a1fd42508830877714b4091807f05ba0cb41748d4d0776364c05386cf0e460ef4084813b1a26008c0238f7911ee23fc48088af12a621643a180710fea0a6c6f88499088e12be20482d0877b0b741968964877704a44b2434380fe0d0c689826f850e09ba1a1c07f02460ba46a6832d05ba04ec1a18e0b1be10d0e1748d4d00621bd416e828507763cdc8fe8d92865b1b3c09182e900fe0b74139832d0036008c0168343077a1bd44088d4d1a26368415e813b1c1e038c06e91fd0a5a005c6c98f37114e23e425785cf0f860654409c3991bfd20461a182dd05620acc8f284cd9a3a1f0c692434385c60b746f68d1923ca0adc343432d82460ba4171807f05ba0d0c37a881106861bd409182e905ba142c03f812305c61c8c1748343065a1bd41de8047014e09cc36782dd1a9a37a41528e0f099a12c407b859f8a5a2e3c6fb44cd91ee240441d885902b201cc0df81c31b4200e40c683990f8637fa196c6ef0dea1b3c26683bd065a35346c98de91bfa04a402c924d0ac615dc6fb853101ee23fc47d8953122e1d0c2cf87f50d32128441c432d8dea0b7414e8d4f065a3652266c6f505ba20421a1c12305d20b8c03f82dd099a0d0c40884cd0686048c17482dd0a1601fc266812305d20b746a68d9302521442266c27307761b3c09182e900fe0b7479b88131296253447c8857096214b426683bd008e01c408488ad053a038c6a648ad81c6353a266c27302460b8c03f8ded1c0613341508109262e3462409c2730d9e1c3a408cded1aa6380c01d829f23ca1a1e71487c31c69144625083328a170ac414e8e071a9e1f0c01d91e51c250ef61de8d15053a344a1dec2a7056637a21ddc6cf11590d0e139826f02460ba4171807f05ba0eec1a182b31a9a364c018813b23f90d0e16e8ded1aa6366401a834287770b746898d191a1a343c196c03b1f9109be37a84ed0d9e22b447a41238a16))) (q (q (ReplayFast.packedGroup 6 0x2e923e3c7fd202a1f1a42dc1ed0cde43ec42cc0c7258920f641e8dbb06c20d946de485586d238da426c7d90cf6492c89987ff004a0294067885b059d210e82590ea907f2cb43c4896b202a32c241ecdbb1b820d7c1b18e8c85770aec9bc48139ad635d41738d8c90234a7c8fe409f8c620f8404f4805a13607fa3d1c68520a11e5e218842f0ead1e360a080e285a3118c47382d08ecf1b1c27685e28ec30434686475f832a003493047599afe35ac16f8d748e8745bc3c491968d9f062484e4687905a2f722efc699105d16be7408de08b3f0b1491d82cc8b0b41b4512456582e219d477c456382e215322a8c2771d810d2e3cb834a8a9b1ebc1ee8c3c8a870f9484a44cda16607d4a1887ed0999150600782588a2f101c97a83c68a231ee41a883c286870d0c8f3450b8192479c78881fe8a070fcc8fa44cd9e7a3ffc21544af947e44d431d85b921c6023425381e3162e076a247c4531fd9123601c9031031d110e1f2891c884b018c3c6421581d6085220fd1b32385102e9588f6882770f9409d44059eee47e21dec109219d0eee91289c70b2e27121a1cf1121f907960f2842a865b38341488de8860b0e5c96542c18672231c1b942b39a6a34c413a8d2a84df00cc8d3421b8f1e0f4492b41fb87a6068488c9049210d06b611991da82cb11bc1e341619d2e0a3474941598066064a09dc1e90c4a4512094c62b244d048e8668269001a3c7a077ca2d1a4103b631a905120b212fc4b340e184624092056c22d1265027e0f4819d217901fe0f48a808017086c05985850205000e16e807f02460b8c0708ded0006002c992402d8a92457a005c07f024603841718ded0942000c03f812305d203846a6800b1bea00b470782e31bda0b7401e8cd319a21c8c7e480ad0882042409d81430fce344c6fb8161013e2034053c03d1f55027e6c98409008e029c21181f7083a37bc6f983a105a222c4421885504ba37a40d6807100ea007c0df818d1b41000e03f812305d203846a6800b1bea00f40168e0f05c637b439182dd00de37dc04f8109027604a46898d93008e029c25081590812111c3fa80031bf21b1440680ef01ca14b43a1895110c601e407640ef99a63344077400380de37dc084813b1a2604a46c9803d02b21024223816119a6334436e8d2900060394077c8031dbd000e01e86dd1a5204ec68981291b26011c20480a70212334c668852d0a86034c001885910d203bc07685630aca082c6fe86f902c9000e3fa8409014e011c6698cd10e4609bc6fe86f90006214c43280ef01da158c105816582ca055c6d081c3003e01b20b2c6670fc21d9a001c7230fea09bc6fe884d0812029c023835b19a6334445e82b3100620243338dff02ca000c00f8da1070237bc2058ec71be60e7c7bd41659bfe011c1ad81651b420e040ab815f1bde082c3b980ed0f26219c2e78855262a063a0b2c04702d2070c1ce806d02ca21440fd8863041603b2159c6cd1bfe0e0c1cc8def1b42056c00f883e84df23a44aa85650ec21ab43a14159814e011c39181591bfe09bc0b082b310a222bc16842b3856601b403881c3035a36846f483811a5e37ba159c35b0006007c6d08381266e37ba137c0a70e46230445982d0835b13842778df90dba177a0b0c273065d0566053804707060e646f78da102b6007c42088b105a1027e03f812305d203846a6800b1bea00f40168e0f05c637b46698cd10e460b7407180dd0aa2027c76f81591006110a0acc35b0812109420f8def1be60e8416888b1117e4c347ab877310263682070c02d0016048c17482e305ba03847168d5b1c8e00ec8f28e59269e1f0c72a40e1805a048c17182dd0dd6010c7a28f7f04b24794139835b06fe03847148e351b4e389c0ad87c31c620aec1518d191c06070c00f85e100922144438807302fa13842e78f5081ef1f0c71840e180860b747a291e505d20ad407080f700de355c6af87c31ac503de72d8e490f863972070c2dd1e8a0a7415a86eb1a4e010c12c837f06b609cc8f28f7f0e4603846d88e611c7a34847258e0d0386007c0ad86cd0bc201244a8885110e201b4039817d0b321e243a140e185ba3d143758d2700864794174850b04e6133407092ae80df050c07b402d8016048c17482e300fe0b74016806f1ab63c247a2406f87123db47ba86eb1e1500b60168ded00de353207bc54901c501be0378499066503864a480b1914a23d2037c6c5027604a40a18df71a26364c277806f1bd20a9460f406f8dea0a1c0d6402d80de00b2056c03d01c6110422580dd0aa21f9c76f406f871201bc71693bb1aa5002e09182e905c601fc16e80ad001600b41c4806f1aa6140c718406f87120ac466a8f751abd00b66f68df909320d1a005c02d00c602b409182e905c601fc16e80e11bda35347078df9001636840ed81c300de37a41548fbd1b26204402380230d9e13a407b81111c0901be0378da103860ba46a682e31bda008c36784ab00920a0c0588df709d24b0407b40b19b42070c6698cd105ba050c0588def02b237fc90182b306da29420acc6db01c61de42a0854d0f46201420286670022108c7a340b18506070c0ad835f0162235c0ac406f9b42070c1748d4d05c637b401186cf05ba0d6c03783830db637bc0ad80b111ae23dc07b8df70286038c29684b109c2177c6f4828302b30b744f040b182b2) (ReplayFast.packedGroup 6 0xd746658d0719ee006c680829106b233042e68f97070e33f412d8cbe86b300e49b9425b8096340c00d8d0109da0bc466d404b901e160200dc5cb1eb500061e5825b0002006c1ad835d0d621e7420c8cf68037000413b85c90036228442b804b0dae1b4436a86cb19fa340c6838d011f064b846608cbf004e0124085807100da13840e184111995097609c8cd88097000402583a319ee172c1cf85cd08320d62025c4091982006c44c88a504ee012c65f804904b9012e12e804b16ca330a204c01b098e33f401788a1113221fc452800104ee102437b43878b92173401983870329102666c88ff09222fbc66584091a1a341c7c080c919a5102612d83cb0c22184c1e28cf707463d0c0ad8f57108e10240258fb9198534362e585cd08320e0c1ab4cd38b923e042e9853313a6051c67f4bef8b9217340198d168def006c2638cfd005e228442b889910fe2294000827704b60f2c2e486110c2632fc024810b1a1a01b466581bf19b212440c883990702341c1e28cf7074634bc13184090dee11f44118d048d5b04d44e944c79142215c3568cc119a617242638bef197e4b8428385011a012fbe013800104ee17242e68049021634340368ccb037e063a085c10b17dd334e0008277006e010465f8ccb0092070c68688fd17df04546618cd9001633d2263c6ad1982009c13b8cff098e00dc0208cbf1996012408b8d0c898f33fc66088a3125e228442b865d0b9219545f78d010dea1c3c27089eb098d2fbe2e492e102c632fc270804919a51ab6451892f1142215c13b85c9007a1ab468092e102c632fc2708021009201cc4e281bf1a2a332a453c7c31a0d1ab62e4803d0dea1c3c27085018f863c9c683401b803609dc2e48500800309dc12d83cb0b92184430983c70d620004453889b0d5a140636b86d10daa33f46818d071f06330497982dd101e1402356c001114e226c30883cb0c26096c1e386b100372fbc00d8021005632fc665825f9a463362000c6110796184c12d83c70d6233ec1d382770b92097c43f8899000214741318d010d5a2fbc017802119fa4b8465f400184ee1724000804917de30fc65f86d71a024b8467e46b186b60d7463b8cf684bf33ec1d3827704be33ec1d382770d6234947a58cf69a4b1bd46808cfb1f6634141d386110796184c12d83c704ee172c2e6835906aa0e041c184350866332c68386d3193e340c45088ff04ba17240258049198632fc9708b6519fa330429a8f8096cb00c42e680ab16c9348e2e485cd1a2f074c0c74d158b92173485f46078c0a181a686c27900420da40e1932d17dd33ae2f0885099d30b741718f7f1a81339e7db935305c23aaa670cfb71d852fb65f682eb05de0b847384bed892e35b416f8d78892f0b8c1768d6488ff3d547cc90508017086424b800b02660ccc23f843710611a9e3168c968017125c099821904821aa4351823b0c762fb4410800b0d2619747dd405787c60f54549400b8266208c00580568b031b848ea405797da207c07f88230266086435485810cba015a2bdc59d191114a62cc8d9081ff1a4c307857b0ccd015e02b852901fd015e02b805b0d4e33823d3c6db0f4d338634988210c35336e29a894e99ab0074669c11700e133466c28d808d43408435047598eb2334473b82e11cdd334617582e51d3532c694c8cea99371e24a134c8b815604ac2bb917697f32fe46744c53845a4ad2011c02325d530c62cd92fe929f00bc4a748fd803a4c4a30fc61f11f9168631885a08ecb00bc3b24c1f836641fa3dac2330f6913ee31984fa8e370f4438d4b8f828a4a123cec5cd171d0bee17d8f868bbb0d9c2ee46d38e4e415206fc12b01bd1896312879c8bc71b4c2f14b1986fe3d8206dc66f01b51fbe3f78b18808b1fd4022473785fe3bda188c31125a102ee05d8736981b3dcc35d8fb08f9f18b43e7415d8c5e4efa0a7c15d029d2fc63188c9a97731fb48cf4ba58c6246ea5c7c61327112c663dc9142962f0e5401f818c94f30b1c0ec82c8948348dc8e34a2da1fa286e0ff864f02d23ff24f0c1e90bf1271e0d79229226118863f78620938b070c0394967860a46424a7c6d7252a253a1c7c03f071e09424b2c49308f91dae411876a8aa3407c39742b385da0bbc6a6427da30a09f42a88de884fb09fc13e82b292a31a0c62945518512381a14bce8b05de35aa143c2870aa23c1414b82951a6515461438d311d260a6474b42878aa20a1c13f82811a710a1e2a88d35050e3b022a8c27d050a0a0c69b416182c21544909827d050a39e20b0c95102c20a241488e9492a3399c73282971cd1154613a827b0aa125268de89489297351c6a583611a89252611081f305a521561b18854925b06ec9f8491d8d7244ea30ccef10c324172234c46901f24a6a48bc22f0b6e4dea487c195003206c477f4319863230c20d6c3f3036618dc0d64393a68e0e4c9ae49018f660684492439ba0a20e6c2f348fd82e645e247dd14d253523e67768fdf0b4123c6031811e8fd71e243fd453987fa06b20fec7eb121e241c33c85210d1612b488b930103fa14e2108c1e9042123a60b48c8a91cf44dc49b48d98cde4312460c1690f0222b245ec471259922ce11381af212522be47687e2915b19ec899888b130a410a455d36d172d21c60b98cdc90d308bc4dd4867a68e0e649ae4865a68e3dac9ae486388f2)) (q (ReplayFast.packedGroup 6 0xe0c1cc8cf702b6332a051c007000233cc02982a701460a4498c8d008147001c0008cf3054e2114660865d0b92195466c8145093e2fbc66580a30156340437f92e123be0bd467e855f1a061b6c29a8119168502ae0008cf3000e211468282a7004e096c3658c3f114625548ef8d0305e21c847c540a3800e00046798cd9093e05144228d05054e33042e489d30146340405591df1a0502ae013825b187e228c49789550dde1b2c2e482f10e421c3c3a384e10f8614b42568d07241233f2051ccc10cba172432a92e123be33f4681855f1369001e0038cd8801300c430786050132024c09e8512800f33d4144825b000233cc2e480070012014c5f780310272332c01580a305ba0bb40718d030a5a153c7c18cff19fa1b5c12688a111fe12c427084e7012e0abc68040a397de332c0158139000233cc5b2803100a60a2412d85c9048e226c45c80a30156340415792e11602025c67e83130a1e253c681853119fd02ae661828904b60004679865d0b92183c1248d050e0602ac67f858302260c8c24187c319f6341c41188090f421dba055c7c31a0e202425186a91071028e5f78ccb0056096c1448247114625542e6800119e6014c018801902722d94330861309c2025c1578d010d9612442518cfd09ce33fc05186a90832340c120852d01aa08943a487f5088e11dc4194009800e33d4144825b079609142e48cbf0156002468082cd01be050627084ed09de33f44e18cfe81bf008412d8289048e228442b800119e609240168d0525ea330a055c0210b920b741768d031f06028c67e8cff0dae13a412688a111fe215c258802d0a5a330c09380e2801332fc010828904b6000467985cd048e228447f8857001200b466180590156006401c8ccb01be070c20440df8b9a016405580190072332c37f80a31a061b4406f8c8b19fa0bd425986db0233174c683402d808e043c0384009997e008412d8289048e228c4aa88a110ae01bc0008cf30b9213840048ccb0732345401c8d07037e058c67e84e919fe028c681802d1a0a322c9888cc2805b050436a87210e8e14b420c4009997e008412d8289048e228c4aa88a110ae0004679806f07961724309860502d2070c0f0802d19fa1b5c2748cff0012043c6618c8b1a0a028c68187210e8e12b454140a38626153c3c6400989d233fc0a08995087246ba003ccf5051201bc12d800119e61724660802705d6091c44c88a110fe217c42b8119043232fc08a841109c2001c67e86dd02c61314020852d1996033c0e1800500d9001e0008cf30dfe009c12d82471142215c47f885f113e21cc44c887f00de00240e1806d000a001c06784ad02f900262708cbd0b8a332c1cc83811a0e33dc004877d2816340a004c4e309d6174425680cf000a0024051806d1d8e080c0e083a50c05104608a92c900ea01c466181c3000e332c1cc83811a0e33dc763839f1f1d086637f8cf519820bac12285c9055e4b845808cfd062a1b6438c84e10a1e253c2998cfe82333304013825b19ea0a2417582471142215c47f885f0796197432a8d010232128c2088bef199612d467e84c70a023e044a78d0709ce202467f81470d52090410c855f08310866354865f0cba172c30786110dc2170441a87630b0e086441245018a5a14cc67f81470831131e67e8d01004e0bac12388a111fe1384124894f0bc6341429685351a0e340c40786e125c912d60008cf300a6330412d82eb0cc219742e68037003202f424884e10492341497a80911489124601b85c90a0110466808cf519820bac01382450b9232fc1668115266a01b403a8315000a138427680cf19fa14b4a1741199a0233d40378119197e070c66583098732229a08cc1bf1982000467986610cba17242e680530612104467e8037003202f409691a913a6141c08c8cfe88231b2c660802704b60a241758247114223fc2e48765096a139c67f81470192274a184cbef02e6332a037c06f197e0c24665825b000233cc2e585c9082233d41448491055e4b8458d8cfd0ba61e9c68344919a02229c2e4933888331aa42e1441180de32fc0008cf30b92104499c838688230a9c98d406f8612332c12d800119e60f2c2e585c90c261814031828f0386078450c8a5100de341c64f85d3114233f442b83870dfe0aa436e8cf5005a1b042088cc1022a0bac03a8a2709c21d349f7441199ea091468182ed062a289a016c5c9007a058c01684e1081333fc08d8074870f341c0bbc7c31a0101be12d860506120f2c309806303c2332c0e1828f143200ac0008cf3048a012c68181771142215c1c38cc10812330c023807300da04440878cff19ea0c1c154806f1a0213b467e440980c61734307860500b202ac00c803d19fa10247de8d010a3213b452744098b9617243d382cc870f096c147804b1a0605dc45088570612332c0e180bf11fa330c1c386e710124752184c25b0b9217341ac8cc1004e06540c88033008206fc65f8cfd051e1b5c12688a110ae23f46618309070f33f436b825b1982009c147824d114223fc0008cf3048a197432a8d030abe0bc429a91a116be34047de83148613096c2e48191037e0f2c30986050b9a065401981e3197e0a3c0208cfd0dae0d646608027049a128c450885710be3e9c47e8cc30b920b741848cf5022a01b403a800509d2033c67f84ad0d59096e1ad836906d6) (ReplayFast.packedGroup 6 0x6a038c0050066097a037c0a3279900f6002803d0b924b8467e8cd9048a000467c800b000a05646658cc1021200bc16e8147028a04b467f8315198614cc0e080a11a0e033c42e8f80807b0974002402d914223fc7c04021828a3362003c149027a0c52002c00719fe32fc01e8cc30222011c010807109c200149958142800b0014003802d19ea000467c82bf00dd01c60168cf5000233e400282bf0e3900f60168cf504b600140168cf5007a00047d78cf8807b00b41208cf4800f00b467a800119f20864002802d19ea000467c82bf066a00b40038cf4800b00b467a8005197e00840008cf91a020a4c0a188a110ae01c4084803d09c213bc06f806719fe330447e810b1986126432f8611106e468c2e0403d9a0232fc01082930286228c49786cb007a33fc03993071a0900f60388cbf00420a4c0a188a3125e1b2c0168cf50016000467c811702223304661830b1a064abc01e40739a0201c40848cbf00420a4c0a188a110ae00b467a8005000233e403a8cc3008e01cc66c81bf094a090a03ac02d19ea34040388109197e008414981431142215c44c88a5000a000467c85bf02c633040858cfb09320cd41528cf300921474039839f075206fc06a840080e332fc01082930286228c49788a110ae217c365802d19ea001400582dd000233e40558cff00ea34140958071008e01246618cf3054a4bd2095ccbf09c2037c660812b0a5a033c0508cc3026e48b2095c4e1000e170a03ac00119f232fc010802d19ea1b2c14981431142215c451892f015633fc4aa800500160b7403a817d1a0612643a287f5107102ae277807580e2011c0248cc3007b33cc1528f730dda1c3a016ccbf0042002c16e828b0286226c45c802d260a33fa016ccbf00420a2c0a1889b117200b4661810f007900b6016807509c200142bb80ab0b8101d665f8317005a091c03a810f03ae330a016ccbf00420a2c0a188a110ae0c5c005800119f209140168cc30256330418a811500e2012467982491a021b6415683ea825732fc14580210286228442b802d19860014095824b02c616fc0ebcd01197e00841458143113222940008cf91a0a3df40eb416380160b740b1424b851600840a188a110ae00b466188a3125e226445286cb260e341464588f519e5092600582dd048a330418a906325e23412123c00b048a037c0be8314815704d466c40058156001465f41638a5a15244a78cfc82834bd4682400599ea0504002407580420a2c0a1889b117200f600582dd063d0016010828b0286228c49788a11232215c42f8899114a1a6400582dd197a19742e285c90caa33fc08d80751a02091c27084e919fa1b740b184c5007a14b42ae8cc12816033c37686ff000a09846794247800233e408d80210516050c4508857005a01c4661804903af33cc15683b080eb046c14580210d9613bc016870f0b4601c403a85a50dde1bcc37886310a42067c49389110add02ae65f80210016000467c84a7015609cc15f82a50286340467988a11146012442b892f028233fc27792af19aa340c1858cc082fb172427084ed19fa151ca1740ab81560cd20a1c00b05ba092c12386d50d960d6c683801b1a0102ae05581418d523362055c1431982002c65f82dd000233e430786550c0a33fc35582350266330c03780ab1a024a0c97d40ab8e3a101c270835b26524b22037ccbf0c1e181414982791a0233cc38e86ff02f9002e307860500de092400580ab04e6050465f829304f23404679871d0dfe0cdc2dc817da35614520a0c0ab04e6002c124806f066e1954302814502921aaa055c00119f202ac010802b197e056466540ab849201bc1998b5900de002c0a18cc1000233e41248141068e340430282f11a061d5c83485b7028a04cc2258cff197e330c1ad84ef2592028402380aa8283002c0378b59055e33040a081438caa18140a1813f0d550506124833300dd037e2e481408017000467c806f03ae0a9467982bf1a0209d465f817d0daa008415480df049a228442b804904920ccc084807109de002a13ac2a904ea0924037800119f20af458082af268a3302157c2f11016340a154c27303af0924197806e82b317242e6838b03ae0562153cb8f19b109d6124883884b704cc66c424980de09060008cf90433129466c41c1871a012a0becd07000233e4037838d09323d2208cc0b119e5028e0ec8cd880df000467c85c900de341c1c6933880df33d45ac82eb05da3304681806f04e60a3413a828b1a0233cc98d8cbe80df028c0008cf900de126c66c40a386b60dbc1ac8cca80df01bc36a800119f2093444c889f10fe258408c87f508960ddc1c58cf70146332a08cc5c91f0633f408c8377071633dc66587730ba61e4a08cc5c91f0633f41ac8ccb0ba6202c61140df800233e42e4835b06ca0dbc67b8ccb18ee0fd40c840d586ee33da051d1590bb901be2e4802f004e33f47c18cc0801733fc003c14b19b1000666c800700020c1c09f849f06650006003806f04b60f2c30986051982009c0518cbf051e00046808c3f1142215c06a8ccb03c2070c47e8cc319b2002c06f8383114d037e67d83cb0c22184c67b83c3074228da06ac3091a0100060518cbf051e3304013800700de096c0008cf30b921bfc1548fbd1986011c05080ab11fa06fc0e18ccb25aa09b2055c85110a6226c5118d071076))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc348f28d071a023dd415b800a803f00046768009006a0c348f28d071a020e24005401b9a0200046768009006a1bac00f830d00363db200fc5c9000233b47a980090a0e474c68080350cba19542ae830f22aa006e8f283891a0e002e3e18cf88013001467a800119da19742e585c90caa32fc0048cf9071200ec0df800b1a0200ac14c801f061e33046818115003633f48e98f530aba16d41c889e313a61e3c683401b8a6a008a005c00119da002467c8389197e001467a865d0b92195436f801b0572002c6838f7520123dc49f5800d19820c3c67e855f1996340c29a85d31686305c13f836719e633dc1d78a7280770004676800919f20e2432e85c90caa00ec36f801b0572341c7ba90091ee24fac660830f19fa157c6658d030a6a174c9598171182d00ee0008ced001233e41c48cbf000a33d46808299003e330408a802b05ba0c3c68186c5007633f427691a10a6a23fc4a9894d25de1c3a01dc00119da19742e485cd0caa474c7a980430aba064c2da8ccb133a278c0ba89d28057340400f800119da002467c8389197e183c302915519fa1464276803b03824f9c683802b199500ee67e8cc1000a33d432e86551a06157c1778b6a805732fc0008ced001233e41c4915519fa13b40028cf5053217242e98767167e23dc14f8118803f001467a8cbf05320004676800919f20e2401d830d01be3dd41ac825923ca455414f8ccb0d86341c67e8cf30ece1bd4622870e801332fc0008ced0c2618141e5803d199607840e1801f1a0200ac0258cc100760c3400480df23ca293c1b68d068097007c65f800119da0f2c01e8ccb0386181430981e1000a33d42e4860f022a012c8e98f530a3616d44ce404b800a33d465f81150056007c680800119da0f2c01e8ccb0386181430981e1052a183c67e8519004613b429a8a4f1a060db40258d068057007c680800119da0e5c453401f997e000467683cb007a332c0e186050c2607840028cf5052a19742e585c90caa1b7c00f8cc100560a8c37f8a1f0d82014c1cb8d070ba633f48e98f531e8a14143a6855c80a733040008ced0cba19548048f71061e33f42af8d030a6a287201ec5c90b9a00fc1ca8194805733cc024801d000a33d408a82950796070c0368851005600f467b835f0bc100f62e585cd0c22184c1ab8ff106a900ae0028cf5052a0004676835b06fe178467b401f800233b436f8cbf000a33d414a83cb0c22184c302803b061a213c12c8f7f05460d6c1bf8ccb03c233cc1e28cf7003e070c2f080490746214446b8a2900da0c6c1f4400b8572095a004c5c90c1e181428c851b0a92474a002c00119da0c0c0008ced00120c140028cbf000233b40048f6b1996007c139829d05620ad46798cf91a02012437a800b19fa13b44e28851114a098c1cf83a31eba33da005c049000233b47b58ccb003e17247a9915509c20d6c1c289c519d633da004c00119da341c004800b05620ad4010c17719f1002e0008ced007e341c1c7825519f21b7c0bb4009800233b40048cf90016340436f84028017332c0008ced001233e41588f4519fa174c0028cbf003e172430786130c0a1c24276851916da002c0df81dd094a0084660803b06220944681835b06f2074467b40218b922db432e8655017e0334643855902960cda005c60f0c0a00143848519197e33f4276865d0b9219540328cd9027e052c6608cff0ab214cc6434009800a332c0008ced0c2618141e581e100120ad40bb4009800a32fc0e1800119da17247a28cfd0ba6287c141829b19e648646804005800233b4181800519f200046768d27265e1ba41c34005800233b400283891da10016000830319d9000600080711995000666c8005000233e400482bd028a01d2004c00119f200140ec800919860084683802b007a3404005824519ea014c14680310272050c44c88a51e5a33cc155934280130084683802b007a340436580050016000467c82450c1e1814027806f00e633640ec809319ea0a340a188a3125e014c01880092352138495c930702c6341435485be8127000467c8005048a002c03782bd00eb129419a4073800233e400280211a0e013c01585c9006e3c9c27082a7007a34043658005000233e467a828d0286228c03a892f19e64c1c155814080df04bc092805383820c52010c00500de00840968cd8804301bc00582dd005600f468086cb06de093c45088ff000a00840298cfd0bc6139c67f814719b1014e002800b0cc219742e6803700ea33cc0298ecd22d100860378021000901be00582dd005600f468086cb06de093c44c88a5000a000467c807319fa024c6798075057a01ba03ac03d1a021bd413d8005006e228c4978899114a002c12285c91e6e330c05184cb09c201d2051c6e316ca0c52037c03d1a021bd413d806f1e6e330a037c005006e00040378cf88127001401b800119f20aac02980a3012501d6365827b0dea1c3a039c00b05ba00ac01e8d010d960dbc12788a111fe22644528005000233e42e485d31f02178c4e984e100e609cc1558cf30dea3cdc6618075235200c40648cc080eb000467c800505560af401e824514f23362039c52d0b9201cc4e9403d800a002c16e800119f2172416192e119fa00bc36b803d00e2332c00d8d070ba6274c1b7824f114223fc7c085e30a5a1384039d11101924a2c660401b871a) (ReplayFast.packedGroup 6 0x3cd446d9331128e288419c80a987f218dc12b404d8f6619ec22d81ef0fb206a434785c70c461e2466e915b0f8e1bec0bc816d12f6260c19f8f3511b6485449289212612105439280a9009a1bcc2ea86c922c1096e8208b0484af0e7421c89668437096c12b821a84b7096c5908b1115222c4c0f7825d131e2c8a12ecb1115224db44158b1484b7097412d8b25152a4db4599867b0f1620ac99e8c3b1675096e12d8a930cf6428c4bd902d23162cc44158785164d096e80d878b067607b433d91070df62a7c227882b152d086e10d8b1c84af095c12d825d96722a7446a8b2e84b718a43c5856b208a24e48e48b2484af2a445908b1320822c4210dcb2b169a2cd454c41578466022c1959375058a1b7c165413784021d7a010cce300422594415863b19c608d4045802108f6473c1fd8965104e11349748bdd026e19dc5d49419172e2e140f68614826f2e845c88baf08262df2010c21b004220b412b4021843604dc671808b0c76096c0ab83fd0a722ea401081990362167c1ca825d17362f8455e901b171109769348b97221a26344698eef1709055e12d821b19c608d4974825d23a22ab45588abb02ae2af480680771569096e09b8ce3046a022c31d825b07f64e040f181b1072a167a12ec079155d096e10d8ce3105646640abcbf9155a2abc5558abb08262aa2059c66102ae3b7c059814c843708d4045863b035e473c29c83fb088a08d4045863b239e0fec67192e9104e086c5d08bc91722441c5be421b846a209c025865b241e022c31d89c7239e0fec1e58ce304361ebc5e88bbf216e2e1210dcbad17362e2410d8bd4826f08d431d825b0096471432d81370d55096e1958257a3322ae2127c3fd2586076a090c66f0bf2243409081e7049d09563279238849f03a48b1424b847226ea124c67b0ce1091e3f6842a84832fb473d8e9f05ca360a10cc1af26c64d942938101009e473a0ecd1b72369075e40982e905e239ba0e8c1d103ae3aec1ae8e7c83af0dac1b08e7483a33b1473b83651d69070675b8ebf06c23b220c9c67b22d5046e9ae90812835044e3178903205246c427940b5816a0402088c1110226046c68741119a3204446cc417d9c5e347c08a8d5c82ef15dc2de41638006358471182e51bf505163418c8282572f142cb859b139d028e372830f1efd01be238822d276101963cf905880a72e1402980a300ca19ec09590ae80a701bc4158b8500a6028c0a2806482b316749d6414b83da19ec27c915a829318cc9504147801a46920a2d27b1485050e1e0915a80a7028c032806f0fa2050c85881430cb220ac0f687e90fc2014c0368146828720ac61281ed0fc2051431b81431f7d051e8538cac828b4fe48944143808624da0a0c267078d04fe007918e82734ebc9f1412f836610141e4412d8e0a0f22095c88b130a428a08cc06720ed0196051867b00ca1fa43f087ed0fa2196408c8bf70f161ff44c18981111221f4490893121a6315c0958ad7025a42c462c412d8fda2fdc3f487e10cb201c40b4812d0456414c531412d8fda1994499881f185e452c7768a6282572fdc33d809f03d204b453141198fda2ddc051867b0fd21f843f686650fa2196408c812b117a20ac56d878b03d21ff44c188891242434c634812da1ce01b2095c1190cf61fb43e8878b0ffa260c4c0887d126204ac0b89052825720ac53341198fa242c208bc6290f163fe48fd40cf8d3624dc80a8f9a815b0f840ba878f1bc5028e33280ad014622f408c40a38fc2033c03280a3015a045c0958bb4807700ec1e4412b83d21fa43f087ed0fa2196440e881f105604b40d983f307863cfc03690a7195d045e3f08ae510562bda067c7e1019e2aea085c6dd0db64142067c0ad01461fa43f087ed0cb2033c40f81170f7a06cc1f983c31e7e01b43f0862921f224dc44181e90215045e92487e90fc21fb43e8865903d247c4446816900da31ac80c8c46819f1f8403280a3015a1fa432c936918fe323c03640ad819e02b409780a307c21f843f6866f02e241b44bc8937033a220c8578ade819f1f8408c882b17b102b6032811700ca028c09780ad105604aa056c1710fd21f843f686650cb219bc94788831e2a42bc62d847107c219a4635906d127240a409480df038a30d40cc87bd126602b425489f30786019c79f80cf18bd04be3f08a46825b31bc57b9019189904ae3f08bd88233019408bc7e11769042e4468bd281bf0f8495640d58cde40e2067c635179502ae31583d3089e3e22051c7e1170d024e22783d50c523e2203ac78b2142260c4c0887d1262414a039c7e1107101c63198bca80df1f843f6844480db18dc5e540658fc21fb4501405382d21e2c456404b835e08ac10f40438cf61f4432c8883202a080c7c687fc807b05c45f8403b87ea22a2015c8ed090d00a646d88ea804717344494021846a477200fc3ef03c1006e17f8fc680170b1c0b08b0080131c9c002c6e1100e1d52000c5c9000233b40048005265e0aec970830d061e0e5c1c4839506fe33f46608d031a0e33e4665802919ed00160008ced001200d40028cf50cba172c2e485cd0caa340400d8cfd0016330400f8d07004205641c482b719964f5c2e98d030abe14d45a18c1705020d9c6798cf7075e0d52010c00119da007c0108d06803f172c2e486e9072e20243d4400b803e00046768009006a)) (q (ReplayFast.packedGroup 6 0x24f213cc46d226109c63198099047220ac1258a3f02361ad435c80070e3a172434887c100ba142458641cb813218cc33e824b047228fc08d86b520a2506c02080070e3a0294035818d002a09b40d8c509160504f65b0905f0852087204cc2391e7216c4415867d049628fc08d86b50d6e18cc35c90512836010400380a5105a1a449718099225e3c9400980150f8214ac4c492a10b9210b49f292d2800f01ac33e82391e72092c3198a3f06560fdc00381430362072c08d86b7021609e409e842d087220b43ab82d5043a2d620e5c1430f3e132477941b190ce001a0a1cf550735001e11c8a3f0cfa0cac03583f7014a3ce42d8824b105a18cc2e4869106ee09c49ef8007028504e69008274800f08e451f824b0c6619f403583f7065620b41bb827127be0cf40528f390b621724348813d027204fc8ec81b1085e001c05d8f8505b506c633e882d067a0acc5b0413984723ce451f824b0c6619f403583f7065620b41bb827127be02942d885c90d2204e20a1c2cd02733d541b18138814b08e451f824b1f862e14035c67d047220ac125882d147e0d6c19e868706ee029464b8ca30f1612740358b5107be1c3476b814327a610bc63a406b80d6127411c8a3f105a092c1ad83770c660cac89c81b080d71274343867d049608e441580a5194619dc3c58f390b6232ac51f8c9709a218b4416835b06ee16243198a8d07c201ac5a8832b04e24f7c0b483790c020e1c4bd89831302436c43e890b0f9e072c2768424870f20ac05286870f16092c651867720864eac63a842f16e50de611c882b014a28fc64b86870f162a341f0824b194619dc3168ba5249e25ac63a9015085e4eac5b9406b8c5a1c34741806b21ea25c21a3c493226109c695891b2814b1a1c11c8a3f1e7216c43198271068e323431680a5232a29fa052d139014a2e5a1a3c687047228fc319824b1e7209c45e286770a420e1c3168379068d0e1e11c863304961a1c1388bc50cee1e2c3e98379224e48721bcc3e107a22e5c9c18a4484e31a1c11c8a3f049609c41bc838719110de611c8a3f1e7216c4343827106f232341c3c62d223d0de63438677047228fc3198f3904e214841bc83478f161f4c346911f232a3fa42f78a75130619441a381e915d10de658686870cee1ebc3c587d30c5a1c343e3427187be2c320d8c539011606c416682cb04e204e21bbc67d0c664834085811a86df12747794363a6ba1afc3bb827486af4ac423f93c30d650d1e4e3849515650cf6319875321d2046a19dc63b045606bc0ee43378cfe320a07fc05b0c1e199c07f8e10866b19fc3d588df0ccd0b96315869c83af075c755881305ca3a2a00bc01725790cce712832f9bfe0b7c71a432d84660ff48ee43259ad239b20e8c75903a20d741b082b681cb003400980e4862b02bc18a4323a7822ada18fc68b2811005e00b801101c90c5601880e4862717247f942b58d7a1efc9c9420982f6434c789820885070ad4141431180063932186c4a1093a202c40484a3086210f421d8311061a0762188cfa100060c3c7b686df23c50a0e1418e76861718dc185430f80060c441878e328623000c711430f85be37ea186c2a31f420ace18682b31bf60bac6b0430d9bda30846a94241a4fa2e0210ecbed048102e616991bd01720872185c68522aa102c3d143098d0a17b2183c2e11ba637641b08dd486070bbc74c42f585ea372475683671d450bd617a8dd106be3a9a17ac36d06c2371a173cdc505de3502161cea11af60bbc75942bf857e0b841748dd6857f350c1718d4885470b5416986b70a8109661518b1904b10af66738ce08577102c828424184820aec1788d1a8577359c1738d7085732ddc22e8b74856b4d5c15a42b79ade0b8473942b59cde0b8c74542b185da3a046ee85ae855f0bb46c4835d1b190ab615682af1baa0d8c75a42af86d20d746e942ad9cee3b3c6dc40dd802e004406e42aba00a2202154c00f1cfd0a9e0578fd083a7074c019818c852f0a5c73b42a586de375416f8dc885471adc35c8f62853f1b7c7bf429b8dd23db214ac6130c220f0a147cebd1da60bb47424285806a0942141d3551d3509fe6ea8de105c6372213dc3e102e218c4402427987ee0b3213bcb9708ba1d0a13ac13f23b23fea131c42f04c509ae23587171ede1eec8fb426396b220a423582631ca609ac17d826b08d6098c7298e1b04ea35641708e2a84eb10b4932426b88d637cc1358e1b05be38aa135c46b1be6098c72983011ab20bac715426388d638ac00182dd05da0bbc6f98d59015e10b416b86b71ed909862378c1e84bf097c1968e0684bf097c72582771bf1097e13d82851be1086e877943106921c0c10d425d8f7a06ec1e3825ba2a24bd411142578312076a081c04f020604040f992cd1f89086e135826d0f7a43220f7c325161905e6119808103b505b63d9938e815302a414782951cf102a6760828b1d1102961e8911e80930124547404d82f61762014c44f20fa00a44704049960e2c143fa820b04b6086c9b68b3d0cf6116c0268b49009225dc510818914821e048e380a9111e0ce446e8946809301345a4936d167a1ecc33d845b03de1f640d4816914821e043c1878702da25a443b888112f61ffc8e3888f112223744698947082a0ce419e8723015228841ec9187220205bc92583ad014a012437a916082db) (ReplayFast.packedGroup 6 0x54418b848b11d623b44778f3511064054498902922fa08147fe87fb247a17d47ed80a1008e1f543eb86c50f6245820c1c6910b9218cc08d84dd037a185c0cc84750fda0d243de806928622aec50687ed07ca084c0b4824903ce02ec079818284271fb433e8633283601943c08763017607e47c88107208e4a7c7e68151062e122c47688ef202a24c43fd85f50e3e0c9c5528aee83a713bc0e98213148e084c0ce81e9170e2f1c0b880df0cf2412a109ca45013e2e120e9c4ef09f2074ca1d8a770426472a0e9c7ed066e13cc0b481d3148e16dc0ce8f0110ee21e479a888322fa03a431883e521ae07fc18b8b6283a704fc33e8633208e074c8ec8f2f069e2ee227cc4f91496027c5ba44f98cf607a42798169040622148148f01148913cea1887ed066e2d2ca0d44ef845e2aec11784ed941a2aa403ac3e50f1601d40b8864f032609244b585f2817719f42e486910cce02ec21584eb87020e0ca0d43938d2219f42e481f50fda199c292852708ee18cc0c591710032464c02d8f250f6e0df63cf89d08043243c01083fe86f707d4430421b87920dec1be941a8317062c4a841678302059a015c451246a00aa08dc7ed066e11d42db867d0c66172434884dd037a046c10d839309862d3a08dc349286211d41f690ef04ce046a26ec34908ea1ef43e28fb507910cde2db867d0b92148c19b929703ee034c7818f9089b711e40dd822f241e45447b3822288ff19ec441901508fe3ff21f4c6930f7e136a1e9c0ff0a4a1e6c77d43b9a0da0f4c86341e18b9218dc6d787bd03661a5403984790e02056c41c8685007612bc3b4857f09ba3bd44b68f47030e416201dc1b300760f0a0adc7bd036611e42e486371b5e06241f781e1077202447b3815a826b07d434b85c903764094859807301ea03c407c8135024e15f45dc834f0032130c1f4855a805305c401444e9972e278c504910713e1138e8838c7289c30c9c32444cf8f020dca265c679108507963f881e50d81132611a940e898f1e0483344c594b2331c53044bd915a2ab225acac901aa284a1edc19d07b508061008ef4894b12945234029889e00a463088e08967479c2858343096224dc0b4864f0956405484b87fc896303248f38343126e19344838ee0815706841ed80aa895f3f5c39744a98b1a12a494444ad82e20f32254c93b0d3d129606a8b86893f23b4242449ba2aa3eb224cc4bd0bd512567ee88c120ad02ae0558b76892330148ad8c2c89071cac3aa411d91d2047223fc16903fd11ee1a68fcb030b03d411a81af206e0612235c3fb0116473a234c68b23dd06168478019030a0cea22ec41b08420f0a22bcc05089e2fd2223cb5d13b510960f4845904e910660b48a5c882b2344562409987a6026213ac27516b1104633a8410814b02945ac441190024354312431f863e262a205d2630bb10f361e687f8881311e439c425b83660fbc23c83eb044e018412d44039e6a42aa1fbc22b22590dee0dd84790f7a0fac1bd83c8827b11e40dd813d21650fae3de847926950fa6405883880e71ef423c807310490f1623b81f5085503f62e780fc8783113c5d443b9835e1a541e383b9235a218c32f87051ee50ee623c81af0e064bd4136822500be19846d743b1a09a47c455643a9832623b21d2c04915390e8e6338c6c83fb29fc53a8a8b14f61f640fe439b81f216aa120c2e9109903f60bd824081f703ec07e801887231a2c318927f0b26134443b90db0c8a240203ac67b02e201d21c3c22b0c7611e4329893322a2471487986611ece36ba132c3ef219505fe33f83870d55018611393830c1250a41fa808b036640dc4f4817f2262099400c83b901ea01821c7c1ed04090e3623b88fa867f15dc86e40b1867e1b1c3c980b112bd0e2607f861a848f082c11d804482373c8c3b482470a4a1c9c08d438788f206ec3de86950b661aa44999151044619847b386a50c3505e60c2817885570aac92540d181a212ba1bcc3f31fd50dde80a8883221d0d8e0f687de86af408c5cb433d9f7e0b6e78881ca84eb031c18d886c84e305a4127424ba20e2e5a0e5c1ed0bf106c6113902482b711e43de8f65035e08944b68661010e06148eb8dae82870f74245413d86921fb442441398946080c0f3903e82373e4406c855c81a7034c87f40b385960e2416440a9845a11a204cc4570c56121404c84fe814b031c0ff40998c8230ca035c22b0c76140c4c4803325cd01760ad85368083163c2678f0c801707b43ec9072800f08e451f86330cfa092c003800b02860d5a005c4a1047228fc33e8007049620b431980410132003c823929f029a002c33e849d00ba10bc21c833d279e4ff202ec71d0eae303410e8b0121ee02a469b8d39051234b2005c67d0c6602648238239253e05340088041147e001c38e806b1056092c416849d092602943ab800b043a46f4216842100b90296249849d105620b421784391e8e01761df871d0c661724348920b0eea01740d84099847228fc12593df0082029433e8f390b6220b42e48691013202cc9e78138816708e451f824b27be0e64020409984723ce42d8882b0cfa1adc020879f0dc21ae451f824b27be0294035882d0b921a4413a87f3085e04f2020c67d047220ac79c85b1049620b43198a3f0b921a44a0d90510236010435b8099039609c421693e504f202cc333852b1dbe))) (q (q (ReplayFast.packedGroup 6 0x15d20d5c47904b906a6177849682cb1ef40b241a588de0de20bcc3f902f1060617e82a682df0e149e3414f8c5a071a098c63111f104be23984cc820f14b41de40ff8cee14ea068c63d1f29031634985708177089c55940b58fda053a04bc6e9256d015e22f85fa807719ec4f0402784720342010c02b0902008404b80790076015c0138aba80af092403b8056804f2e5c01d8021004e025e0108177005638e2010c069005619f43198481007606bc98e8097137628fc81b891503120604010409782ee2764015803b090220c404b806902ee2e5c4e6844f0826272a01dc03b07aa310201dc03b016a2e6403480fe816b291c01dc06900762e5c33e8633122623bc1e0848480772e5c01d8a6880d302d4015806901763ce433e86330d22172424089bb147e16c441887ed0f7a50c423a8daf025e1c0426f80130e62108c33340bb805601a48128177090202ec1f280c500f2284a062c99f008a264205dc02b00d2409424080b500f22bec0158069204a02d44dd8a3f1e7216c42408079106250c43ae8a1308ea1fb42c4867d0c661a442e4867b09da02ec26e81f903ee06f479792772502411c94f8781029a0c5c24588eb11da23bc86d90151262046c3fd87fd247a1c7c32585fd09c2159c5528aec816b05dc10989d880d305dc015848100d20f541f280b50c8601e4124805700ee284205ac3cb1e7218cc24080b5035e27ec8e786cf0262075205ac67d0d22172405a40698902041c0b78069018a466455d40c582ee00ac33e821713da26b482781890f66225422a8eeb03521e04448893111a650342fa83ad0c5a0a044ff937f137901a6083816f00561204062807915a601a450a40c582ee27b44d68337133d009e3d984c9005628fc0bb867b078a011479c85890cfa18cc5778af315d21a2c268862d004e01dc82781891cd61c7c3c084fb03ba44ac3e3819912e6191c4254027808a2ba431687b30cf612041c98ac912d625c44b9878b1106231c80a890525221ff439f873d0c9e191c3ea884b033206940d58ee902d20dd410380270a6a031429784f0842700ac0bb816f04250f1602292e91355041e015804502de041c555437b805605dc109c045135505be015848102de44b4418416f805619f434885c9090202d605a837b106102d679c8633136e16dc418816f016906e61ea8b9681ff03fc639417782ee2f720bfcd3b1c12043c3b040b58fda07d48128ef108ee088495281b9016a10aa04bc189268e3ce433e86330d2217240d7833b263a1b3c28383fb012e366c02788211e3d05de01583c5042612044188177021215d45d4923511da1f8c5cb417780560f14109802b090220c40bf81090cfa1a440bb937d093e06ec3de847904463f8426c810082ef042479c849f0376454423c8177044505fe319817f093f29145cb80ff17510fae41887bd067f454449984790c3607cc19f8222878f28dc03a8b748427084c0158481106244b41e2c04515710e4e5648ae90c5a4382109c213090200ac41880450cfa1a442e4839306f62ae21c9c481005620c4022810902de2ae21c4cfdd0732415a1a8c3e5091623b44778883126202948f0923c866f19f4319891311223baa193c4590f5e409c61e848502d223bc3bf941a863b18c40f4908908b21e044d48a8085ff0f7453842678cfa18cc34885c92546052431089d103ee06dc0964151827e08044b78100825b07943df812c805712040158830803f06cc00f404788b20f742a6874f239605a447785f7283624c4388402b80562f7201dd235115d00ae0158b9726da011c1158ab88057011c11582350cfa120401d89d702a2413c3c08ab9175248c4228802b02963cd4086821082a308ac55c826702a22ea2133c3dd170909261ea83dd157d086e33d8fe922b62b8210bc9ad13ca331c4f641d587aa0f744ee403b8fda08ac11a867d0c661a442e49241286211d43de8daf03661c0401d83511796061c0ea83c700be3e44333872f26cd074e08593f6808f12044188047148903fe33e863305fd011e5ee8047049219f4319867b01fe074c5cb891311de22144c087e318c6032451641d38902042411d81d307ca1ef423c81bb175248d4476848b063a4b64586814b07da1e041e18381283503fe02384810492042411d867d0c66074c07f8b97122623bc3f18ba881ff18cc0c5837d0cfa1a442e487bd08f206ec79280ff1f6a086c1f540ff83761ef41f683eb1eca099c4b69061042e03fa17fc91311de1f8a124ca45049208bc4eb4249808e2ea49fd8ab882a348d4228849e823724c492e91e10be9011e3ed8481008e042411d811b17ba19f434885c902a22e5c522867b021219f4319891325b222144c08a1b0409084e52281d380ea2e1208dc23b02de046a023c481008e20c20c1d15510c9011e02389d682df11dc0fa87ed0cfa17241c98c83040105460fa87ed216615f4a18411b847611dc3f681f50d2219f42e486671906149408d92a5078a080422582fd05fe0524905876920ba1aa462187b682371fb40fa867d0c661a442e490b30f7a06ec1c44047808e08bc083d36d157101a633e8633122622447758aba808f074c5cb822f0d522f740c186910b9218cc08d84dd037a066423a87ed06921ef40349431148a19ec0f487ed0cfa18cc1f2824902d205bc0b5941b00ca1e043b180bb03f23e440839047253e) (ReplayFast.packedGroup 6 0x1f6c09b8ab909020fdc22281e507de10220f2c3f702ef2e5c3d983d5107e2ea209bc4431489046644b87ca8227110c92f8a6114da0f5441f40b7942e110c57f40698886292201ec021007a011ea1f8bd0807b011c01e4055953e4e0c56a404787ba0084034403d822601540898681008e18ec01e83dd004208ac41386ab17a202dc2dc919b0f1e4ba464b93b517924ef46718b50822700f4023835b090204640898444823300845e8867521a6429c48f864f1302428457d41138c7600840d7822b07ee44847f1844d0226434c49188f30e9d044e1ad848113a632d4774878b02d20ea43a740478232044c0108bd10f1e188c4df80468233044c0108bd121a6248c47983dd119a49e421b8b5905d6050a089c02117a2434c48f89811246222c33a817b0f1e0d6c0c8803d0f4a43646da90a1140e08bc57d403d87ba0084034803c814b00845e8403d807a00845e8867521a6429c93c891f0c9e03244c08bc92142209c650403d87ba008401e80698f5e466c5e8403d82120d6c010803d17a2188c33a817b0f1e434c85389bf1246247c327888b1302428405280690f4a2bec639863b045627ec4db81371b6900f61ee802109022f44311867502f61e3c86988cd214e49e493a89bf1236248c48f81e70c9a193c063833921b6222c4c090a1014a00f4034c437008f209c63a403d848a0d6c0c8867f0a5a042434887a5107a36d46678445080e100411d82730c4206ec23990b301d200f465484f5129e32546f38639097204b201ec67f1906014c65d4021808e008401e907b1709011e0349421008e2ea2062c8d5172d02de4138a0880ab209c55e404780d200f4010805520f62ae40238b8480ab00f4115867d0b921a4401087e703ea199c4fd80b71fc63ce40628633035e44841fb931d00aa044c29540558b921aec35f87c10c36016c02a914e822700f489080210cfa0fdc2e48fe30fce08ac79c89fb018a1dac226869103ea41ec319848125d2086419a83ff23e605a45ef854d170900f652280690a8600845de803c80d30084020c82717bd00f65c280210082209c01e811302e205da020c67d0232483c01e8a4503ca01a4020811b8a862ea2020c17107ba2f245048c750cf207b4857912511022214443888321b624244768063019219e41ee8633214a046c0a18709021e405c0208caa83cb29140b886310cfa046490783dd0042179401e86330b921a440fa88270402158c256844d172e06ec8a387ef03ca0ce4951878124b24872100c1f502e218c41ee85e50b922f2450480c903fe22144649029244e4ab45cb8199228e11cc3f781e50672133c9514119970a04645228171007a01a40bbc2010c620f9457e8bc903d2132a08cca45004204644138bdf0a8612b45cb918d17510466522817107ca00f45df89d725b20462034c827004100f617f802100d2209c0bb803d17120c74564403d82ee01a401e8201a03a2ae201ec021104e2bf40f49091007a0cdc63a844d172e06ae404826682ef01a40bb8327141905de0108827149101a6034886902ee0f741f2899882ef0084413806910d2278c0348869132e05c4318886900d20084319867d0b921a4450485430ac612b44f8844d172e07d43f7826703761e043cd921d025a0b044b54069804218cc33e85c90d2212040848069226a16cc2f28fdd20ae12dc11d90f1027e1e544038557253e14948b886c109ae1bf428940698c66120408480690476008479c867d0b921a44109905120b2052429e815f1006199a089ca13008e2a32034c0690042209c0d583e502ee044c61590951801044e0d5806902ee0f940dd8021104e18cc33e85c90d224294109905113a2052425581f1042e044c10042178a460fa43f24201992e425462e41138212019c08988ef090a11341004213901200820d5c021104e084c03481778376042401086330cfa172434881f50fce42cc23987ef26ca0f4c1334069821200843198481287601a411d8827136e085c0d581770041085e52a8a13008e13120d5c23904920974477848b021a2e5c6558391192d01a6a1d80210cfa209c0d5821300d21d4410b85a9228202fc11c825d849223bc442848503fe05c422b42498c6619f44898b96842f06ac10b4239a12a30042568b96842f00844138481021218cc33e847d04022024950421394aa2a34a108a68835700845228177886e01a63188021104e2d6418d83510c023b949bb402b890a3cac91e4021890200ac01081ab00d220c40bb8079070e2aea0bbc1ab02ee281a034c1ab00560084240883100d201e455d87bd0c6619f42e486910376136c30d4069804200ac240817700d23ce40d588310f7a18cc2e48691133e27cc1f28fef135a06ec19f41ab805600840bb86330902011410983cb07ba0f8c0d5911d106210244d39383152106ae10983e5079600ac0228021090220c450687bd1e7218cc33e85c90d2206ec499847922a206ac0f982230c363d942b984db0201084e015802100d21204109911d0889084e01580450cf63ce401086330cfa084c10b85b11e5241a411c81ed0fb2284c918923509da25ac43c8ae915e62bbc868846915360fb467242398056084c022806915b9085e1bd8213804218cc33e85c90d2212040dd82131062136c6d64213804206ec0158f390c661724348848107d5075611389c6838f089c23541bd870e)) (q (ReplayFast.packedGroup 6 0x10dc56c4073804210fc010801d0376007c034808d08f21204039875d00fa10dc5c28083927e24d486d804107ca490c06a802b0bfe079c326822501d203e42b78ba280fb007400f8481011a01a402081bf048624cc0f38b85005724fc49b88830cde41d40204029975a03545c4401d803a046400f8021172a1fd400e80410c620f943d98029034207ec3f1844f005623ac47788cf126240a41d583ad00c202c48c3401d804210fc020802107ca023440a80690cde24fc5638937110601f45ba924307b605c40cd819f08ca0b9410181ff11ca00740f5884080fb010421b80aa80f7018c041807b039a44c40cc915680eb01040df807500fa0f1c5cc407d927e24e481480410c6202649138b8880eb007c0208b8300ea05c465c83cd189901863d983d50f99010e3c08789209e2f42020c04300c202ec034893f126e220c020866f00c202e41d8804303d20814012807d126a3cd4775835b128223cc46d820f0422121c0d181a701422ea45ac82e1081d02ee2288ba8817301f405bc43f00410186522807d00c20fbc0d9801f090240ac41b407d970a010c5228069287e491c0b4802117a220242f4406180d224fc5848043957201060208a45008601a4337893f063224dc441807d0176042411380b700c20b7403e811a816f06bc16e807d0176089c05c8003127e2504479893711060c64337801f023a04841fd938109fa05a405b904d07aa2e2a090ce41160a0f54245411d85ba046e240844080c3096c030904d02d24e0458740bb80fa275c49f894111e624dc44183190cde06bc06381210636072c0ff859d028630040b48b371922317203ec93f128223cc10580bb021206c4662807d173502ee00f84810176303c09b40bb8902046c00f80bb071a03a409b83f513ae24fc4a0886f11e624dc44181af02420c6c08e859d028618f4608413793ae24fc4a088f3063606e424540bb927e250447982dd088e02ea08ec0c7023a07fa08dc93f128223cc18c811b09160f540a18137027604f45cb413b86322d4209bc319163d046e18d89b08227429c5e840b790163932049c0e30d06377a021ca4500d224fc49b80b7011a024c5d480d90226096c021811b13b1010e12d81ed202a1e644e9815b0c6e010c8d64113835e11e4337893f126e220c826816900a6044c1139429044606d407c877b0769044e49f89371e2a007c24089cb21a607844e940d982322ea2049c0d9023603645d481ed0686024c00f848103c22f447578bdc8127024c5aa8b91022610fc5cc4113927e24dc441866f209a05a404990150f3244a40898b92823710fc5ac40d9927e24dc78a801f09022ea408c81e101b104660498b9680c327d40308b3a82271e0481e40d997a2434c5c240bb82862e2205bcbff004102be0858716814b19ec851408d803e4a72034c01f17ad015e21a88328083007c40a929c807b1a0c2c8402189fa007e0108481007a007c8cc8bd10082116409d8a44803f007c4eb40558cea19e45e1401f807a010400f802117a219d42128055086e2ea202ac055091d00f60208ab900ae0234974801f0cae1a04907806900422f44115863b0d56029401e8c5d191a32240f687dd063e4dba052c3cb017500f602b808d25d2007c32b8681241e01a40108bd10cea188c2e3863b007a1a345c281c7175207b43ee936f08a6261c4c58b450e1a24a42908b46811b275c0348021003e2f4433a803d170a2ea40f68453087e09d2034c057007a01a423d8b8480d3275c02b801f1fc611340108bd10cea10dc0344057948a046c02b8435003d01a65ac8275121a193c9ed88ea80af00f45c240418082007a02ac7af00ae256c441810d071d011631187890815007e45d8bdd008a007c24080552332275a02ac1370149011605287890cea188c01e8021008a01540bb80690c7606f40d980af25d208d456e879919ba260c0b4892114ba07742ea808d082902be052801f008a01540bb8069037a2692034c0a5003e011402a8177088601a450687bd08861e2433a86230d2206ec23c8657045e24cc8a8913d22621984331875d241e136c30d86a5015e29a453d8a7f14ea162c0fe40af81b21564800855c80d3110c4cb4055808a02942218a4507ee2ae2022c01f014a00f4022805500d218ec05b823502262b340578ae082274ba45e482350c76029401e8113130624847908c9b02d229748898c1482271e241328490816f18ec4d789e713ea08ac057c41919b9015601e8481022611f402a87b307aa20fc5d6405593de2b545fa823522da06d40c24045814a1e2400f8623007a0154022806980d20292022c045281a25d4479807d87aa12144ed8abd089a3f6202ac0a508861e2400f803d073e01f431d9121036626bc56692e9046a01541f78bc907c64ef48498aea80fb007c05289a1231a02da022c9ef15aa11ec5fa401f97ba0794052801f00fa01145d4407d89020424123803d1156430c5c2401f814a0794022801f175901163c486750f3231440a5897b021a100a00fc03d1712042400f8433088d007e2408109048e00f45c4834d03d24db45cd83490c76188c3c4900702d2007c1f781b3008a19d408c83e3161e324403e8087178200647c880af00421a8c35482011792460c06485288403149c4f540af817e02bc4368205089a222c21589851fcd046624581190bb623aa0f2cbdd014a) (ReplayFast.packedGroup 6 0x328a05cc2dd0212031c6da8d6301ba4af2041cc2b000e08dc416863b0172282465d803b0106328c01d888b130a220433d8f390b12001c4db820b19564bf43c58c710ff902e600380c71411020e3a080fe80af2f6c02b8041151a2bf4035882d0105015e0208a4920de2af2015cb59014200ac02b810d01be2e0c05c882d170d02e621780b912fe2dda05cc19d03d205a40b98bd1000e02e4a0d89df0f0225144bd89831e6a40b4444917d2436205c87e80e917fa1d744628bfa81bf038401580570142043406f811902e2082c19183e10235046621b8bd881c300ac04f805681bf027c08c80df105a4f7206fc82d000e05c4070819d037e07a41f08fcf01be046c3c08879089a220c4ec8b9921fa099c5e3410d971200ac02b80a117b6027c08c882d000e282c1f0810d093a128c8c4410d83d218c413d810d022a083208dc19d03d225dc03f8641221104663898bd080af015c5eb40e183d202c4771888121b1015e04c80568163118477e405790622f7c522802b01c22d6402b92e702d22f4433a81e90406220480280b1085e429c60140b1a5ce05a406c4057816230a45e887af00ae2e5a080c7d30f5e0114311878902d21f1c196936a81632f440f480b1204649443d7900b085e2f8a070cbdd00562d641ab92e702d219ec0f480b90406222c4c28945085e312a06cc6750089032620e8423078502e6802923081631e447f2888c805700ac050882d17ad02962918f1c80e302ec5e8402b805602940388b830056029403880ab17b101c60388ac900e202ac55d4071816201c45c340b38f121042038c231016640fc0f387f7046240fc33081e708da06d432980e1037602c40df81490f023d1c319867b0d222e244a289831112080c0b480710f720f0c1e483f11f6902ce0588c2b16b219ec0598bd102e60112059c1bf085e124c118867d036a05243c082b900e502c611881bf01562d6c05c80b1207e079c089823108da194c9be8f2903763f8411186910202054426c87b900e102c611880b9226a02cc0b88c550162329431883e10342032496381c881771ebc2b240b198aa282c9378057016102e611880b9207e079c05d8113000e276205dc231017240fc0f3811317c208c405c846d036a194c0df81490f0205c431883e1243a25ac4b988c710fa0dd40e28197048a018c03381ef06de2d0205cc0b3197502de0df8bd103221e9485480ac816710bc2718b968163001c5e840a5805601f4052801d180e3214055c78b02e2064c4b5887920a5029600e9195176900ae0158099014a10f45b840a58056026402540a1803a2eca04cc01d105a2eca015c02b16b101b631b81b300da41643dc8779078501d666b821a805700ac03a882e80f718dc9c3407580ea291403d807d00d62aa203ec01d16f101ee418806b15764b9c0b4878b097901d603a842f2242008203ac01f01c22832015c02b00ea2e545ed8b83220e2e9a03ac0750056290c8378ab680eb00ac025c01d176100ae015804b00fa026455e926900ea2b4c565910700f62b7a04cc49d09261ce2046d1071751020e5cd8b89046e1ecc02b8bd117c206bc33e931d07a21ecc33d878b01062eb40f687d9014a493c30a897b0be217bc226892b238a06d45e4852101f62f32041c67b07a21ecc89a8bad0d4e493a03ec02b00f3292403c8a3680f71e2c0394079946a441c51c404b803a01e40258acf15ae2b9c8838ac0809711f400e804b03ce2edc5c68b9d13362de203cc01d14c6293452d910714dd01d6039878b159101ce33d908c80d300748a48c071872320402bc3d12335010600e8bb6805720c455c906f1489008600e8aae803f28ec00ec01f008206fc240801d041608fc0ce81e907ca01a4337893f126e24e44a08079110640a447982051fb6122c08a89d6803b2ae4015804107ca01a4337893f126e250444188f300ae01cc563848b089a0c5c06c81bb00420d2c7208ba907da0d8c030801d0e962f1200ec01d00820f940df801f090201d40f381f3040a0b4c05f82bc80eb087c1128243237a049c15e40618f7e050202bc93f128223cc49c804107ca07d403a8ac70916113402b87ed027a430418d83171c822e5c03089d680eb07d449f8939205224c400e804100ae11dc3f6813d21822d540b691870772018c3848317053202cc5804057803e120402b40618c620f94498902900c201ec38480b280e700745ac402b80d201cc55c8b8500a624fc4a088f3127240a4337801d00820f940df801f0902490c272903302e204a4015814303322f4422682e524ba079c03187090532087c121807500fa422c3ae808280fb014c097880d026901d618b8481080243041658b0480e701cc240801d088101ce0348ab9170a07d434b893f128223cc49b88c7110624e4337801d00820f9492184e5206605c40a1819917a21134172925d03fe0c5c11280630e1201cc3ed87e70626487c215833906e2091499a82c9075e0b32039c317008205c40fa8697003a0f940df8481080201d43f38313243e10ac19c8371048a4fd499a401d816e00740348021008218c41f2807312ae10dc5bb4073803a01cc554401d80d224fc4a088f3126e220c49a90db0cde007404687bd00421f8400f8041037e1204039823f07ca490c1ed903302e2035401581430bfe113417281ff0c9a0c5c4128063022a02fc4d285692802)))) (q (q (q (ReplayFast.packedGroup 6 0x20b45ee8075026e0f64020882d0942128c24983cb172e06ec81f865304463f8433086630cca10e434880b317a218cc27580bb1bbe0efc08d81d916b104de020813714890106415804101bf1a640104041808220b4415842d01be054208ac12f17c1037e21c842d008220ac06f8bdf157242ec5d440df951a037c5094041822a20ac251807507961a640df82570081045641584a300ea0f2c34c8bd1022a10b40104115905a20ac08a80dd02a332ec545812fa7ba2bea06ed3c901ba1e2484c8a8d142629a43d7900a822b20b4415863b0a06076c5cb8169022a32ec57d916518e50456415810fa7923c8406ed011026902c668c8e31052637b204ec5c9013901d605080750d3220ac01040a7a6a2426203ac0a10926128c250849d1056029c21c843b085a01d465d800717a210e45ac843b016205cc0a88abb087210b421d913102921d5c083894904fd02c621c842d08762a2c6398b5925d204dc09e81db0eae0e54993828e80eb001c5e8812f0f12057c546817302a221c403a80b1015644c4066814918c9029e415849d094610ec06e8cbb0946127441580dd08722d6421d8115014e18cc33e810f13b1029e21c843b17a205cc4ec81bf018e355c0538daa822b10b421d8a8b18e618ec09b81e3147a2bea06ec439022a056a05dc75701ba0e6405d4115822a02cc5e886330cfa043c50441158f5e42e45e886330cfa275c087d1891a3a04540878d57102236720adc42d02b62a340afc63b0a06076c0b4818917a2337492d87b3186d056e0ad8a4481bf29a44ce80df1465056e0ed8169031203645e84151833a07a433a81732096421a0a4c5b7261d050e9058768827b18ec09e4141a86242cc3ae9174827b08d43e44137845604da09dc173016104de31d833b0716473a09ac673247104be33987890c4625f2096d05f0bd504960928ad0825332646498c9d0b16329a093c013246504863818fc0823f0b7416b4113801a044a085c6830215047601a9342823746f47d8906b03ea3e1208cc59b0af5044e35a826c80d332dc0348b70821b1d046514107800e10b416e8395020e05e48e2894922fe0872083c1b505ba063c246800f05a60872080c27715b903ae1cb83950d6502ee05d935c81bf031c15540dda68e02ee2a38f3881731ae435f8754816f389471a82e11ac502c633a8f211246247c445898104aa081a056c0031b6502ae66e8b68814f037485f4083a68e18cc33e896280e306bc89140318062206a034c7411939012e16b8002805743a43aa402180560084025830d00f9012e020802b00960b7422587a509462f440b981bf03224fe46da404b805600845c182dd0896128c25084490d2219f4319800703063ce405580930eb610a41874021805600841868021093a0084251802b05ba11240349025008200840258083014d012e0388bd1037e012a055c5c905ba32c41598427013b43a4241406980560084186806880ff0bbc6ab406980560104010806902e20f8403f80a7015618c4626809d15ed029e57c809f1971020e8ca8bd880ff00ac16e8449004201041f08171037e128c24e9293231236ac58b818d1be200e41758d5680d301a4416807187c20b74224849d030617242518f390b121a4416e91891be20b7c17682eb1c323b546ab8429084e15143ab4069861a02da025c1910f4a02b2010c041005601a4025807f07c201c416e844b10121a4434084410fce506c0df814902be0c4c31992a3004246340538171003a113408d8ae280430f840588171037e008408d844d00e208ec16e844b088206ac04140b185ba112c22083e100e207d43f3847303761a043488171037e0b742e486330fde0c4c05887810f3604b419c83731196231c43e896b20a502c631981f508e64a8c053d21f085501fe16e844b088205c40df801d0c620f8405389f9231a2b9c389827b00fe3204066844d035631ea053c3e1003a1a043488171037e031c13d81ff24f22b9c4428c8108e607d40dd89312052172431987ef20a607143c08067254631e42f2812c80d300ac020804b00d20b74225880b101206fc20083e10d021a4422087e701762f442e486330306029a034c1bf08020f8403482dd030618cc2e4844b0d021a4422087e7037e202440580a7a0b241440a4815f0626029c90f81d681334b2c24d8250811b0b74186844880d708b48124057a79e0b5a020c04117ad01561148ab6808f246c491902d11164a1c40c4041808200ac02b882d00d60234023809901722f4402a80b1004e040461440b1985208dc16e87571832278c3a081068133011c9748c2913c602c49fc8098816308dc31d867f0d5616244db913525d2011c0f48c291822278c60e87d30c5a031c075821508fe2e5c43588f10a05011e02380b1017308dc16e80070306038c3ab80de816308dc31d867f0d5616244db92e90172281c65480c7016203ac5cb92e70a0605a403181ff21be047a05cd2e90172275a046ca3503d2044c0038a8b01722672035ca45170a2ae4837806b011a2e5a07fca8b0e8229ea070c35d1af9037e25082b28107020c16e80e303061104404880b1a9a358c0b1836508423552058c1e91dc602c444086410bf102e63c580999fca00ea041c01d018e03344fb4057813220c2020c02b00ae2f6c0208a8d185620b404187a517a208dc0f4817b0f1e02e41048a0925d2) (ReplayFast.packedGroup 6 0x1f640f6867b0016069419c838306fe128c88e84a117a21e2491c897b11b60cbc20b4049800e2e5201dc1e9041619ec005842d000e00ec11980a700ce24fc49b89391106405449891f1040a05a4841938100e601245cb8b2918b901ce0d2911d06722f4425080730fd5029e005803b046600c48208eaf17a244745cb409584660fe421c842d034a098488e838307020dfc5e884a12702076c3c48fd31faa344416a8e90807707a433d800b085a00ec49f8937110617e48f8816913e2021649f893706ee3abc8948bd10f0240f4500403b885a001c636800b000e00ec0d2838306fe128c88e8bd109421e240a58e3505d637fa01dca0500762204041d221172d00f60b48781007a2f42005c00b00eb10e45ac40659d5e2f42028c0f90736185c111400b80162912022ccb31f7d002e005804500ca128c0288493094210b421c866f20da24dc441893920521a5403a8bd10106252457d4083885a10e40428683010602540f381ed013a494c56f40958d06081405f8cb1072e459c8988afa810b1d5c041894915be0d8c5784083a36e08140f68baa80eb46fc46c81e703da2b7c4998c3480a3128c032869524562f442e4819d03d218ac3378439085a1284836917b126e03a444191f10fbe08140b480bf02a62f1c34180511e821cd407340518d0602fc8db8cb10a8e0142022c00b006219ec21c842d102a3efc059893717a2220c80a80450926128c250807515ba252400187ff0ff6193c3c08205017e46dc65887570d06459c8984075808a12047df8939205224dc80a88b5110618ac33d810906b607a4876819d22f647c410280e902d602fc061814d00c6461c0e6846307ce2394471889d117e22dc1a080730ffe1fec3eb8c9f05a20c841794073817e1cec17782b306fe389a022cfbf126e4054441893511b619ec21c81ed22521f6492591330f021ffc174816905de105c24e8339073a128424e84a3231202ec997804480a30e5c2f64031800e2f5a005c439085a001c018800b16b601445188a2b132a18a46184051800e2dc431589c918622d9a005c051006219e4216800700162a244cf8a6b0c52166c8b98362801701cc003800b14cd01ce7df8377126d019e003842d174d01460338051140d019e018842d00a201942cd885b18e5014621c80310a5a1d5c06680e30e82128c6b040478c6a1262018c439085a001c023803116b628cc4e48b6716e23efc0599129126e24e45e88883120640a41c4868322662dbc0b481588063128c023842d000e00c4543899d14d224fc33782da8063001c21c842d0062281c4f88a05127e21c4318867b225207b43ec893712722f44441901512060e24341820522661ffc4fe80bf0e76000c1778f1b1e821274255855d231216240e184f680632f74018867b018e10b409d8fbf17a224dc49c83890d060142018c67b018e001c21c842d18da1f6443881cb17a2221444583890d06240c81489851926019c250814b0ffe053c39d80030b123d048de855d00620442038cfbf225216740338939120640a40a74065800e2f62028c883120640a492585f903fe31743278169189d011e21c842d000e036c6508b57193a280419e8c6280871d04577404183660fd40ef4007800e028201bc789014d009e9f68040800f20ac34c8021085a20b4415849d0946124c0138043000e2f4401b8cbb18ea4f2466e813510e205a44c08a8d25ce24c40458b97276a2cb41eb8b50806f20ac416803717ba001c5e893c900ca1e2406c813501ba05cc4c1913114f624840429427177d00de0038bd1105620b4974803701ba04bc0234043887220b441584a30086038c3ab805116e6328c65d8a09021a4212028c82d17ba010c216849d0942128c013869100ca01c45e886330cfa3ce407580510a0e219a028d0470b92026c04a91c300a2074a038c0d902e62912032c06517a21e2406c807302d201c2021c439085a20b4415849d0942128c013913501062dcc65d8a0918ea031c021807501be2a32021c67f0086052a041c4a3226a19fc216882d093a128424980270f5e020c5e880750e72413c88e8781172e499c03980ab18e5020e3d784a3226a10e4216882d093a124c01385cf010631cc5038b59018e02ac0938a8b039e05cc81a8d3c8157281c31d8739136e2bec8dc8ca8810710b424e878901b201cc0b48173148a01c631d807125ce2e5c2308100806f41a430685b70cfe195c48b9131043e049401b810480cb18ec33e818900ca020a03ac09b0d221724319837d0316025402893f723860e5c1ca941a808b03dc71a404194ae0f4452f40278142010434c849309461284415882d000e00845e8842d087219d4013817300ea44c40a48757020e2d6c02280aa820f05240038bd102e610e42168107129202b203ac027037e1a644158021085a01040038bd1105a037408a40278082001c5e886750b8e1a644158021085a20b425084a3092601d41e580270cae046c53f8a8b151a29a43c493c9128a44c40f6897b029211a453d40278d3220ac010842d0082001c5e8882d094601d41e58151008e04f40134047905a20ac09b4027972e1a6401084390cea10b401381db02d22d640878afb18e6328465d8c9524de116c06680470bad05460038bd1105620b4974813781ba2a2a06fc87117a10106050882b0082037a08dc63b239d02ee0e18d188083)) (q (ReplayFast.packedGroup 6 0x13600e81af0cde078c0ed861d02d23fda01ac035003a007c1fc906f170a2ea41258bde806b124c00f801d045206bc34b8699259a06d41118fe10cc2019c02c804f009a0194091806304be00d400c4063802a04240314065905e0c3421e8b01050a4812026c04d0e390166033801d045206bc7f081b5002a042400f906f0d32078c0ed8f190c6e1c740ca92bd007e0164091825f00c707bc198405980ca4814417843d1601013648e92bb01a1005600e801f00b2005483784e8802b007c00e8229035e005400e804d00e6129c0398329003a41bc02c801f172e018c0354073803a08a400f805920de2e5c035849d035e40dc45981db0e3a0a1c006826880d72c7c5a89107166d00561fe808b06564774249806a801b003400a80aa80d7088c898803f27e9018e02c801d0452076c43d801f035e078c31b88b30e3a01ac0ca801500c501ae006806384d2097a02cc9d7003a05e41148346804f05e4013404d89260204013c2292261007e00e8229035e11b41118653036a0fcc81f906f00ce24b402c801f213e4c7496f401f8cde00740338bd11dce24dc441934902d204e200ec01d009a01bc00f906d004e18ac07b40278d32009c0268243204a01bc00f801d00f1007e00f804d948a013403588290c5641b449c9029244e01cc5cc804d02aa2912026c04d00ce01ac522906d00e624e481489311052009c34c808f17e601f40d09101237e461c3d983d90e122f440318c490c6a13540428c1a811f0134522906d00e624e48148931126e3c5403380270d3242645e88b971bb606848329101230e1ecc608870900c6312431a84d51832021625584b080fb4194609406b80d610c42ef4073948a01bc337817120da24dc441813880df019c5c2406b948a019c082404d804e019c4e540498b92051201ecb9f17a100a60bd8b7e804f00f401380670052014c337801d009a0374200804902e241b406a9243251a0b9449c8199185e018c77881f508ee497486091930e1204cc14382cb164d013601380670052014c34b801d037611e43de91ad009a07d485980f101f2145c00f906d126a436c03594390626147c398808f0912050463e406b804e00f400f906d126e3c540b8866917a1013601e8027003a01e4024c027003d00f6033807d004f00a40248107004e20a41168101021e3bc2013c067020e00a423891cd009208b40da882900a61a5c34c906d126a24e486d89312052009c0fa86191de202a494d826321821d7430681990c2603a4629803d00d601bc88083d9026212fc09485bb009a0574605406f97d202145f5403d97a2064430f8173247e368c1d39250804f019c083802908e2473411681b506a6009c03780f90cc607cc11186170b0e1db46008ddb23d9009e01e810700ce08b40148471036a0d4c024906d126e47343158829183a009c6008c191bb607b43ec8ce5076d009e8e6866f0d12300c60d802703da148471b8e4519ca103449440519ca238ec1d08e48807b019c014804920da24e481489371e2a041c4148c29172e42647fa85a1007a314a026c0850ada134460440498092043403380291052014402680a900e62e5c5458ddb01ad0146024810d00ce00a4238822d036a20a4029869700a201340fa86191de24304306861300d62f440c887a5215205ec0738de3172e37941d38dc280d71a0c397814325410136024810d005220a45cb8a8b0e3629a2024c10d00ce00a42388829045a014c34b866f0d3206ec3de8933227a454403592db19be19840248073009a033c069863501da451c54240d38eba19bc7b3861b0c3a1a6c49a90db0b59033e53280cf14f901365e8804d1e2e488a039c07314f501260dd804925b603d4331866100d608b40da869701a612ec7b3861b0c7e130c2af93590e4e0ad495f40f7927240a407b410f833248ba026c66f0d322f4428680e7009904360338a3481ef489c5c640298052028203cc0d5173900a603c80670bbe041c218802920da24e4814862b01ee03549138b8a80f3177c218806700f2041e1168067204a2914082cba901aa2e12080d06d127240a4315922701aa055461a40f796ea40bc5bb40eba0da24dc44180d512ba31ca067c629019d0116336804481cf173c92a409585de025206fc0670aa10376a1d8be4811b019c04640db8542047206cd07b061503360338f5a818f019c22440c380ce112a05dc067088902ce03383588157243c0c640a786d60a9204acce90351008e01184ae810b19ac254408387fa055a03bd26b056d01d633d85f880e7163453f4067801610ec050406585ba32c443a82b280ab12846584049845a09e2021d3910ad5002e0058007105d00ee04189348017002c0038838801701d45ee800b009205e411992b5085a00ec56e800b009208cc0bc92b500aa18a43ec800b009208cc01d867b085a001c032806717a2062431b807721060e9438f8b970f66440c3e3896b0f02405482d80430ffd019e3148233085a001c3c4900f247205a44c0938112620e948958b9680cb002c04a804880ab002c024823302f24ad401d800715e9012601d800b085a01240338add117a079c4f8867b10b23efa024c00b009201940c481ed0cf624fc42c8084809300ec00583f9000e01cc02a804917a21b3c0d78ab68093001c02a8cdd02d201243d98ab708e206bc7f081b5107e0f5c1278b0a80e7) (ReplayFast.packedGroup 6 0x18742b0856b02424bd449b8003110640543ff864f040a02fc02a828509420532005c04301321fd401184a108ce010c022800b061e1e5c2aa87270055002e2108121077d00263fa800b0012010c00c804900b61fd4011805f07e200d4237805321161ef434a8699047a128400f860d0c6a4f442b080610192036c03180e30776170c0be401f8086002400c804900b61fd4011805f07e200d4237805321161ef434a801f004e01c403083c30192018a004c0430032012402d87f5004600d4237805f07e2014c84587bd0d2a1a6411e84a10012183431a93d100c2032403180e30776170c882807080c717243418c8301be1da2004c05b0d3208f43fa8093003e01c4341806320ae482c9e7800900fa1da2031c063083d01c65518b5f013e28ba031c6990df23cc438a920d021617ac1dd85c304de05f202fc04900321a6411e80431602016c02f8099050a402431a90f701dd017e0248043006a00643fa802300b61274237805321161a6411e804316021284902937100761c7482b8169127e142c49b91c11545016e4ca8155138101263fa800b0091013e34190e8809300d43de846f00321a6411e87f50086008c02783f100b64554024860d27a215841a7816f053a117458b92a724e1012634c823d0046010c1f8846f00a6422c3de84a1004e144422e8049275e415c9384027a2aa185c0db8b170bd6179c90593cf23ca05bc32d8769001e4e64013842a80931ef434a85c902ca101422e80c9009249c202dc04f07e21fd4011803500a61ef434a80190d3208f42e4805b0c1a128422e80c9061e49c42a28cb080b71a54021809309420112027c49d0fea008c01a846f00a61a5400c8699047a010c02f804f0c6a016a02fc09904a2094c089856080b7006404d871d0fea008c01a846f00a6422c34a8699047a19b4021804f0c3a15842b58121126e000c44190150ff61ffc32780750f1626cc2508062809f010c0498331008b010c1598cb10f2e109c341809c807b010c01e804f154d00662e487f50d3218dc02d8637008600d434a806700a6024c00c808100e100663fa802302ce11bc84582610b9218dc6d7805f07e61ef434a81b3080a3d9c2bc8019008902062519244803300640fc845d017900f60f48b53007a289203cc683019501ae03c806a80f720a45ef807b157101f62d380a4808710f4021407ba2162ea203cc1191926166464e40738052309a00cc5c90c6e00646d78087030e475a038c6370b92011200ec01d17ad01b6085826a8087001c0218bd6809b02c40268d13053237e2035c12b13a901964dc89931366446c4d14063a6d601346fc405d8052309202cccef1992174c678404fa16a2aa2023c04717a10136058828d05163482023c029163a2eec595404583661a543de8fb504c1010e217802280771c7413586b504d63e4c0234027a43e3cec2c3402397ba019c0138023003a49ec5544027803a2ab4011c02300ce49ec5c2402380ce008c0218c00804700a401386370046172463185df00b2007c4f8402780ce07a4026402380462eac011802703d2002c5bb803d0076010e08b8b968077002c01d8023004e00a4341846f14720fcc647806c8077008c5d58023007642d463a403b8046002c5bb40238046009c0058b87018a002c01d804300521a0c33783f308de01b40b492492099010e0058023094900ee0118045004d00966f7835f1be1008e93d800b00520094013903b00ba008c24a866f008600ec4ac4043a0822f9a011c0290d06014c24a87d903d219bc237908b16f625642ce8627126a24dc49c90130d42010c027904511b6220c48181690f02492c2f680c10956130424e860d0d9a11bc34a93d102ca0ce40118703082e1b0416787230ee222c44a184d30e1613c202ed27b1855009e00e8aad003a2aec02e802700510176005802500521a0c00e849524f62b0c0388a0e808b442c65d4025808a2eac022802513e218a487c89391262019c02e8b7721c22e5a02ec0290c6e172434c805a808b00a401286370c5219bc022910b21f2013c49a89371e6a220c8e3805d0d06282c4f6846f07e6019c5e7806c80bb18a487c89351e6a471c01486370b921a645cb805b80b220ba022c01d157600a401280278c6e18a4027402597522f74013862921f224d479a91c7126e405444188db03da14b401485cf0fb2492c93d912900860114012878300b645f40b58241082e0d14461885f011a485a02dc0250fb224dc80a8883126a236c0f6824100ba105a013c067004d016634a81b304c21ef489c8fb4809f41142638042809b29a40758c00807b239c836402997a2019c014817b170900a65e8920700ce00f401440358d324c0a014c01d1551009e00e84b4803f19bc259401d814200560148015003e00740138035009a2f4411481af117a196c98e88290c6e11c411181f303e2198483786970d3201ec07d801907960ff4081805b0c361eb43dd80af009e4e74639404f8b12146c1d1404d97762e5a01ac029003a41bc0338c00804f00a400e801508e200d40138bbb0099009e8378027180100a624e8028809b07545e84029803a08a40d7801508e2088c45e8067011200a403d8bd0806b007c5cb40158926007496681e7045206bc7f081b5006a0ff47878015009a021c138801d04524b340f381af044606d43378203110624dc34f80fb0b29))) (q (q (ReplayFast.packedGroup 6 0x1d54371918105f6000424984a30942344405c800b00ce10840069431002a20f400f9153274a4c7c0a6817f009a26ca00ac00b00861cb43aa8493000e20bc00691f70c16013c03382a91eb100362108429000e010c39687550dc6460439b82fb0002124c25184a10172002c0338f3d044200349e8873302c20b1c00f80150d06415c03c8607028e14fc96b815302fe019200fc067007a007a006c00d09461cdc2498043084210a439687550dc60bec250800b009e005400f8f2302421ccc79d8c8320e20104856800f0a9603cc8e1401f80ce001c0b082c7077e011a00ac04300ce007a006c4930086108417d84a100ce001c2e482950e660584163804680030c0403392650016154c2a784a30942010c000918120aa1d54361800d001614b40218b59002a38b46f68e2f1c5200b46ec8ecb06d200fa016c0a7007e38c200ac00b0a5a010c5ac8067002a00dc16f8e1f005a3ab40538b84805b0b7c144802d1b9a3744053803e805b00bc1b4803f049a00b4758403780862d640338df1170a36841b68332802b00546df8e8f1d0e0db45c2401585be3aa46e58369170900360338007001a014c417400d8086031c059803900ce4994005855509461284025800c8003019c02180b925521ca400585550946010c05c84a100ce499400080c70e4e012c00a8039016600368ce8545001a3e4200ac4930946019c9328553000e1cec01e8bd1002a1514211883d00e600a401091f723d200dc52940159a12342c66640018086031c03392650016154c25184a100862d64024804b002a172400080b317a20b7c02c40158e52002c2aa85530a9e010c03380151dbe108c0fb8057007202ac8ce405780ce49940058555076620f4028c067000e0172025c04326822d62024c0430172019c954403f8dae00bc14884e7252a30fa01ec683255217b2011c3071295006676c83551b923744008836b1ebe36da00bc2e11a7d004e02180c68017128402b8017094601bc0218067003245540038b590096008c7bf8edd053e1ae4005803d00d203fc00483fd172e3b6424980130006012401f809126b500fe03585c303820bbc6c78d8b0742361a01ec01700862d6425180670032008c02d803f08620b64001400b8086005c2518b590006008c00c81bf00ce04fc021800a806701fc7144023804e00f45e8804b093a128402b8017094601bc021806700324554011800716b2031c0348009172e018c07f81db01220cb4071806b0b8600cc210841b00a1018e0ba83cf04fe0be4031403d8942015c00b84a300de010c033801922aa001c5ac830900e2031c0348009172e0f3c00182f90842127401e8e3700eb0d9c7274071861217ac31b80fe806701c416180330ba60b9a038c2e305d23342025c0430946019c00c8251001e094c35b801700962d6202bc0190086019c02b82a30946010c5ac8003002d01b6036807106be02546e24071860635ca036c2bf05c60ba41af8d7c80c737541778d4680af128c00c80431ed64794007830500ce0044127829b002e01bc011800716b210c403480ff00122e5c1e784a1093a015c15e405b8552036409f4045857a016c1af804480c3019c12c405b9d7236241708ea4802f128c011849d002e3932024c0431f621ed200bc04316b20c3406384a1094601bc00c802300ce005c14d8f6b03b236cc210835f1c7d005e0218b59061a031c25084a300de008c731836d06c236cc71f801308420762009c01900861abc03380e301ca005c82f8083035a004a022c2bf1b9d00f64a582ef1ba90066037802300862d6401e84a1008a0064024849d05060a5c251805a8093010c5ac849d0091006602284a10046010c5ac83cb0032038c119830f00b7060418a81da808b1284011804316b2128c159804316b2008c01e84a1093a0184022842100b6128c033905f1b420d7c6f740618046017e25084a300860c3c5ac405b894200f4011804316b20a0c02284a31be101269ab80458842011200cc0230031011602281810092016c17880e11afd016e75c835d1d85012617582ae808b0ac4156403d80862d6418680c68047010c01187568077019c0518fa31ebd00d60e8832480673a746bb402b80ee49cc73e40278086008e1868b58802709a4119804307fa0cac196808b001a008c2cf93b71db50036009800c80470b2c80182c4803312840218b5909460aca00ac5250e56155a004c009002a006403d401f85523cea00cc43100132f74004802880173b7416b4009802a019c00c80430012161449b888316a6002c0b88a24801747c486c90b115410026251800900160cac1f887f50046119c34c882f0d2a1ef40299431003e183431a93d100c2117406480630fea010c3ab8003061e00cc0b791e2803f1fd4011800b0012006434c804308ce0fc400f832b105e50c4013915500561a0c01a829b025900d60ec84211e7a0efc150814c80671b7c799402ba2aa0aea013c82f28621a5402180450e0e0c3a005c49d0946010c00c800b160200ac01386350e3a43dc725402b87be4f62013c7f500460064021800b007a2c040048027062e010c8c483df16c1009e02180992862481401d871d00da02d40c6905f0066053497a827c8017128c005401f8eae1a0c05c8d11255243a495192a10d821fc40fb872d0855002e24e87f50046119c004866d008600d434a94310016) (ReplayFast.packedGroup 4 0x4671b80751b55002e210800a801f0084731400d804e0034210800e801b0034011400f804e007c02f400b803a0042002c00b0032019c00b8015002620240b793cf000a0f2c007806f023e0112005c00b004a1ba439d8019002601bc033801700da009c0b74025901200540078067279e047a00cc00b093a002c2518067002e0064012400b9012002a012c0331c9900664078019012d0016033880f279e0012011c01b017500861b680ac803f12740004007806205a49238006803b0b74030401b80862d6200cc2dd0171005e16e829a800b0b74002401585ba4792009c2dd1ed5004617b8b58801b0b74063400b85ba030a003c007003a2ae2004c00910aa0092004cda91b560d746d0400180ce010c5ac80b90942000400686d320aa03343968013002e002c0518015001250c4010400b802e004c021800d20aa1cb405c80cd0da6000425184a10016001c0089431105d00460218b5900ce00548aa8f5f007600f40088bd106aa0bd407e8022802f010c00690550e5a02e4000800b00ce005c8aa80a3007a014200bc4a30086005a006c00d0002128c25080430172002c5ac8067000e4aa400c9155014600f4014926d016d0066021800d0002128c00bc05516b100563ac802b006a0db41b58ed90032005c6dc400d8036001c41780430e5a)) (q (ReplayFast.packedGroup 1 0x4c00080a1093a128c250801b00de000c0068008800701bc00280110016000c00783108023004400a8db506be390a00ac36106da36a2009c0270141) (ReplayFast.packedGroup 0 0x380a1093a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29311 : (runProg 6 (evenMask 217) (s29311,get4 s29311 0) p29311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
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
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h78 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4405 u23 23) u56 56) u87 87) u120 120)
  have u81 := (R (R (R (R Z4406 u23 23) u56 56) u87 87) u120 120)
  have u33 := (R (R (R (R Z4407 u23 23) u56 56) u87 87) u120 120)
  have u97 := (R (R (R (R Z4408 u23 23) u56 56) u87 87) u120 120)
  have u14 := (R (R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87) u120 120)
  have good : Claims4 f s29311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3184 u30 30) u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z4879 u56 56) u120 120),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z5604 u56 56) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2224 43),(R Z7307 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z178,Z3451,Z178,Z178⟩,⟨Z996,Z5042,Z996,Z996⟩,⟨Z1625,Z5778,Z1625,Z1625⟩,⟨(R u109 Z2358 109),Z7440,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3641,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1131,(R (R Z5313 u23 23) u87 87),Z1131,Z1131⟩,⟨Z1870,Z6430,Z1870,Z1870⟩,(R u113 Z2613 113)⟩,⟨⟨Z489,Z3876,Z489,Z489⟩,⟨(R u94 Z1339 94),(R (R Z5515 u23 23) u87 87),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2043,Z6975,Z2043,Z2043⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3244 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z774,Z4947,Z774,Z774⟩,⟨(R u94 Z1497 94),(R (R Z5639 u56 56) u120 120),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2244 43),(R Z7327 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,Z5209,Z1018,Z1018⟩,⟨(R u128 (R u94 Z1666 94) 128),(R (R Z5833 u56 56) u120 120),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7576,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z3713,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5350,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 Z1892 45),(R Z6774 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u43 Z522 43),Z4750,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1361,(R (R Z5534 u23 23) u87 87),Z1361,Z1361⟩,⟨(R Z2072 u56 56),(R Z7173 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z827 u78 78),(R (R Z4973 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (R Z5689 u56 56) u120 120),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u45 Z2300 45),(R Z7350 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3559,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1034,Z5237,Z1034,Z1034⟩,⟨Z1774,Z6050,Z1774,Z1774⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7647,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z394,Z3764,Z394,Z394⟩,⟨(R Z1275 u17 17),Z5388,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1973,Z6904,Z1973,Z1973⟩,Z2754⟩,⟨⟨Z573,Z4800,Z573,Z573⟩,⟨Z1408,(R (R Z5558 u23 23) u87 87),Z1408,Z1408⟩,⟨(R Z2100 u120 120),Z7200,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨Z139,Z3380,Z139,Z139⟩,⟨(R (R Z959 u17 17) u23 23),Z5001,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1591,Z5727,Z1591,Z1591⟩,⟨(R u109 Z2324 109),(R Z7390 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z296,Z3596,Z296,Z296⟩,⟨Z1098,Z5267,Z1098,Z1098⟩,⟨Z1837,(R Z6250 u16 16),Z1837,Z1837⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1311,(R (R Z5439 u56 56) u120 120),Z1311,Z1311⟩,⟨Z1995,(R Z6928 u16 16),Z1995,Z1995⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z615,Z4829,Z615,Z615⟩,⟨(R u60 Z1429 60),(R (R Z5586 u23 23) u87 87),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2200,Z7253,Z2200,Z2200⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u94 Z3197 94) 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4900 u56 56) u120 120),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1466,Z5617,Z1466,Z1466⟩,⟨(R u107 Z2228 107),(R Z7313 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z182,Z3456,Z182,Z182⟩,⟨Z1000,Z5049,Z1000,Z1000⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5792 u56 56) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7448,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z353,Z3675,Z353,Z353⟩,⟨(R u94 Z1136 94),(R (R Z5331 u23 23) u87 87),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1877,Z6466,Z1877,Z1877⟩,Z2628⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨(R u94 Z1344 94),(R (R Z5520 u23 23) u87 87),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2049,Z6988,Z2049,Z2049⟩,(R u60 Z2958 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3294 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,Z4954,Z809,Z809⟩,⟨(R u94 Z1501 94),(R (R Z5648 u56 56) u120 120),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7333 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3501,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1022,(R (R Z5222 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u128 Z1670 128),(R (R Z5848 u56 56) u120 120),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u128 Z2481 128),Z7590,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z382,Z3722,Z382,Z382⟩,⟨Z1241,Z5354,Z1241,Z1241⟩,⟨(R u109 Z1931 109),Z6781,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u43 Z531 43),Z4772,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,(R (R (R (R Z5538 u23 23) u56 56) u87 87) u120 120),Z1371,Z1371⟩,⟨Z2077,(R Z7177 u16 16),Z2077,Z2077⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z905 u17 17),(R (R Z4978 u23 23) u87 87),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5697,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u45 Z2308 45),(R Z7356 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u14 Z262 14),Z3566,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1038,(R (R Z5243 u56 56) u120 120),Z1038,Z1038⟩,⟨(R Z1780 u97 97),Z6174,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2525 49),Z7676,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z398,Z3793,Z398,Z398⟩,⟨Z1281,Z5403,Z1281,Z1281⟩,⟨Z1982,Z6913,Z1982,Z1982⟩,(R Z2760 u56 56)⟩,⟨⟨(R Z588 u16 16),(R (R Z4809 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1412,(R (R Z5565 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7217,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z160,Z3390,Z160,Z160⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5008 u56 56) u120 120),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1601,Z5738,Z1601,Z1601⟩,⟨(R u45 Z2330 45),Z7406,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨Z1105,(R (R Z5281 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1850,(R Z6286 u16 16),Z1850,Z1850⟩,(R u113 Z2557 113)⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,⟨Z1321,Z5463,Z1321,Z1321⟩,⟨Z2018,Z6935,Z2018,Z2018⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4841,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1434,Z5590,Z1434,Z1434⟩,⟨Z2204,(R Z7293 u16 16),Z2204,Z2204⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u94 Z3203 94),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4925,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1488 u30 30),(R (R Z5621 u56 56) u120 120),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2233 107),(R Z7317 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,Z3463,Z187,Z187⟩,⟨Z1004,Z5195,Z1004,Z1004⟩,⟨(R u94 Z1654 94),Z5806,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7484,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z360,Z3683,Z360,Z360⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨Z1883,(R Z6748 u16 16),Z1883,Z1883⟩,Z2664⟩,⟨⟨(R Z508 u78 78),Z4734,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1348,(R (R Z5524 u23 23) u87 87),Z1348,Z1348⟩,⟨Z2054,Z7016,Z2054,Z2054⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z813,Z4961,Z813,Z813⟩,⟨(R u94 Z1549 94),Z5658,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7338 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3521,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1026,(R (R Z5227 u23 23) u87 87),Z1026,Z1026⟩,⟨(R Z1754 u33 33),(R (R Z5858 u56 56) u120 120),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u49 Z2496 49),Z7625,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z386,Z3739,Z386,Z386⟩,⟨(R (R Z1250 u87 87) u120 120),Z5362,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1955,Z6796,Z1955,Z1955⟩,(R u113 Z2719 113)⟩,⟨⟨(R u107 Z547 107),(R (R Z4785 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1389,(R (R Z5546 u23 23) u87 87),Z1389,Z1389⟩,⟨Z2084,(R Z7183 u16 16),Z2084,Z2084⟩,(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z930 u81 81),Z4985,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1575,(R (R Z5703 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R Z7371 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3574,Z276,Z276⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5254 u56 56) u120 120),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨(R u43 Z1789 43),(R Z6234 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z7695,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z402,Z3810,Z402,Z402⟩,⟨Z1293,(R (R Z5414 u56 56) u120 120),Z1293,Z1293⟩,⟨Z1987,(R Z6919 u16 16),Z1987,Z1987⟩,Z2780⟩,⟨⟨Z593,(R (R Z4818 u23 23) u87 87),Z593,Z593⟩,⟨(R u60 Z1417 60),(R (R (R (R Z5573 u23 23) u56 56) u87 87) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2172,Z7225,Z2172,Z2172⟩,Z3105⟩⟩,⟨⟨⟨Z164,Z3412,Z164,Z164⟩,⟨(R (R Z988 u81 81) u87 87),Z5022,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1608,Z5746,Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z7419,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z328,Z3618,Z328,Z328⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨Z1858,Z6342,Z1858,Z1858⟩,(R u49 Z2577 49)⟩,⟨⟨(R u14 Z471 14),Z3862,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1328 u30 30),(R (R Z5499 u56 56) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2026,Z6959,Z2026,Z2026⟩,Z2893⟩,⟨⟨(R u109 Z657 109),(R (R Z4855 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1444,(R (R Z5594 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u43 Z2211 43),(R Z7297 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z3234 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z758,Z4939,Z758,Z758⟩,⟨(R u94 Z1493 94),(R (R Z5628 u56 56) u120 120),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2240 107),(R Z7322 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z191,Z3488,Z191,Z191⟩,⟨Z1008,Z5203,Z1008,Z1008⟩,⟨(R u94 Z1662 94),(R (R Z5819 u56 56) u120 120),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨Z2435,Z7567,Z2435,Z2435⟩⟩,⟨⟨Z369,Z3694,Z369,Z369⟩,⟨Z1212,Z5344,Z1212,Z1212⟩,⟨Z1887,(R Z6767 u16 16),Z1887,Z1887⟩,(R Z2677 u120 120)⟩,⟨⟨Z512,Z4738,Z512,Z512⟩,⟨(R u94 Z1352 94),(R (R Z5530 u23 23) u87 87),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2062,(R Z7056 u16 16),Z2062,Z2062⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z823,(R (R Z4968 u23 23) u87 87),Z823,Z823⟩,⟨(R u94 Z1556 94),Z5671,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u107 Z2273 107),(R Z7346 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3546,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1030,(R (R (R (R Z5231 u23 23) u56 56) u87 87) u120 120),Z1030,Z1030⟩,⟨Z1769,Z5868,Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z7639,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z390,Z3760,Z390,Z390⟩,⟨Z1254,Z5371,Z1254,Z1254⟩,⟨Z1965,Z6843,Z1965,Z1965⟩,Z2731⟩,⟨⟨(R u107 Z556 107),Z4794,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R (R Z5551 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2093,Z7190,Z2093,Z2093⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u81 81),Z4990,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1582,Z5712,Z1582,Z1582⟩,⟨(R u109 Z2316 109),(R Z7381 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z286,Z3585,Z286,Z286⟩,⟨(R Z1093 u81 81),Z5261,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u107 Z1819 107),(R Z6242 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2549 113)⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨(R Z1306 u81 81),(R (R (R (R Z5427 u23 23) u56 56) u87 87) u120 120),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1991,(R Z6924 u16 16),Z1991,Z1991⟩,Z2785⟩,⟨⟨Z608,(R (R Z4824 u23 23) u87 87),Z608,Z608⟩,⟨(R u60 Z1423 60),(R (R Z5579 u23 23) u87 87),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2178,Z7236,Z2178,Z2178⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z172,Z3433,Z172,Z172⟩,⟨Z992,Z5030,Z992,Z992⟩,⟨Z1617,Z5760,Z1617,Z1617⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7429,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z335,Z3633,Z335,Z335⟩,⟨Z1127,Z5306,Z1127,Z1127⟩,⟨Z1864,Z6410,Z1864,Z1864⟩,(R u113 Z2602 113)⟩,⟨⟨(R u14 Z477 14),Z3868,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1335,(R (R Z5511 u23 23) u87 87),Z1335,Z1335⟩,⟨Z2034,Z6967,Z2034,Z2034⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z664 109),Z4867,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1451,Z5599,Z1451,Z1451⟩,⟨(R u43 Z2218 43),(R Z7302 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u94 Z3188 94) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4885 u56 56) u120 120),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1463 u124 124),Z5606,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u43 Z2225 43),(R Z7308 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z179,Z3452,Z179,Z179⟩,⟨Z997,(R (R Z5043 u56 56) u120 120),Z997,Z997⟩,⟨Z1630,Z5782,Z1630,Z1630⟩,⟨(R u109 Z2360 109),Z7442,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3654,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 Z1132 94),(R (R Z5327 u23 23) u87 87),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1873,Z6434,Z1873,Z1873⟩,(R u113 Z2614 113)⟩,⟨⟨Z495,Z3878,Z495,Z495⟩,⟨(R u94 Z1340 94),(R (R Z5516 u23 23) u87 87),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,(R u60 Z2947 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3246 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z775,(R (R Z4948 u56 56) u120 120),Z775,Z775⟩,⟨(R u94 Z1498 94),Z5641,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7328 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u1 Z199 1),Z3496,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1019,Z5214,Z1019,Z1019⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R Z5834 u56 56) u120 120),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u128 Z2477 128),Z7578,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z378 u16 16),Z3715,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1227 u56 56),Z5351,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z1918 109),(R Z6775 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u43 Z525 43),Z4768,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1362,(R (R Z5535 u23 23) u87 87),Z1362,Z1362⟩,⟨(R Z2074 u56 56),(R Z7174 u16 16),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z829 u78 78),(R (R Z4974 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u94 Z1567 94),Z5693,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u45 Z2301 45),(R Z7351 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3560,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1035,Z5238,Z1035,Z1035⟩,⟨Z1775,Z6118,Z1775,Z1775⟩,⟨Z2522,Z7648,Z2522,Z2522⟩⟩,⟨⟨Z395,Z3769,Z395,Z395⟩,⟨(R Z1276 u17 17),Z5391,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1976,Z6905,Z1976,Z1976⟩,(R Z2755 u56 56)⟩,⟨⟨Z579,Z4801,Z579,Z579⟩,⟨Z1409,(R (R Z5560 u23 23) u87 87),Z1409,Z1409⟩,⟨(R Z2101 u120 120),Z7213,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨(R Z960 u17 17),Z5002,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1594 u23 23),(R (R Z5728 u56 56) u120 120),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2326 109),(R Z7393 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3606,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1099,(R (R Z5273 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1841,(R Z6252 u16 16),Z1841,Z1841⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z5446,Z1315,Z1315⟩,⟨Z1996,(R Z6930 u16 16),Z1996,Z1996⟩,Z2827⟩,⟨⟨Z616,(R (R Z4834 u56 56) u120 120),Z616,Z616⟩,⟨(R u60 Z1431 60),Z5587,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2201,Z7255,Z2201,Z2201⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u128 (R u94 Z3199 94) 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z724,Z4903,Z724,Z724⟩,⟨Z1477,Z5618,Z1477,Z1477⟩,⟨(R u107 Z2229 107),(R Z7314 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3458,Z184,Z184⟩,⟨Z1001,(R (R Z5052 u56 56) u120 120),Z1001,Z1001⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5795,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7449,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z354,Z3677,Z354,Z354⟩,⟨Z1137,(R (R Z5335 u23 23) u87 87),Z1137,Z1137⟩,⟨Z1879,Z6486,Z1879,Z1879⟩,(R u60 Z2636 60)⟩,⟨⟨Z505,Z3882,Z505,Z505⟩,⟨(R u94 Z1345 94),(R (R Z5521 u23 23) u87 87),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2050,Z6995,Z2050,Z2050⟩,(R u60 Z2959 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3300 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨Z1518,(R (R Z5649 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u43 Z2249 43),(R Z7335 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3503,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R (R Z5223 u23 23) u87 87),Z1023,Z1023⟩,⟨Z1731,(R (R Z5849 u56 56) u120 120),Z1731,Z1731⟩,⟨Z2483,Z7593,Z2483,Z2483⟩⟩,⟨⟨Z383,Z3724,Z383,Z383⟩,⟨Z1244,Z5358,Z1244,Z1244⟩,⟨(R Z1939 u97 97),Z6783,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u43 Z532 43),(R (R Z4780 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1383,(R (R Z5540 u23 23) u87 87),Z1383,Z1383⟩,⟨Z2079,(R Z7178 u16 16),Z2079,Z2079⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3327,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z906 u17 17),Z4979,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R (R Z5698 u56 56) u120 120),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u45 Z2309 45),(R Z7357 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z263,Z3569,Z263,Z263⟩,⟨Z1040,Z5245,Z1040,Z1040⟩,⟨(R Z1781 u97 97),Z6182,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u49 Z2526 49),Z7680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z399,Z3794,Z399,Z399⟩,⟨Z1284,(R (R Z5404 u56 56) u120 120),Z1284,Z1284⟩,⟨Z1983,Z6915,Z1983,Z1983⟩,Z2768⟩,⟨⟨Z589,(R (R Z4813 u23 23) u87 87),Z589,Z589⟩,⟨Z1413,(R (R (R (R Z5568 u23 23) u56 56) u87 87) u120 120),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7220,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨Z161,Z3393,Z161,Z161⟩,⟨(R (R Z984 u81 81) u87 87),Z5010,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1602,Z5741,Z1602,Z1602⟩,⟨(R u45 Z2331 45),Z7411,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3614,Z309,Z309⟩,⟨Z1107,Z5284,Z1107,Z1107⟩,⟨Z1852,(R Z6288 u16 16),Z1852,Z1852⟩,(R u113 Z2558 113)⟩,⟨⟨(R u14 Z460 14),Z3859,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1322,Z5473,Z1322,Z1322⟩,⟨Z2020,Z6936,Z2020,Z2020⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4845 u56 56) u120 120),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1440,Z5591,Z1440,Z1440⟩,⟨Z2205,(R Z7294 u16 16),Z2205,Z2205⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 Z3204 94),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z749 u16 16),(R (R Z4933 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1489 u30 30),Z5623,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2234 107),(R Z7318 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,Z3464,Z188,Z188⟩,⟨Z1005,Z5196,Z1005,Z1005⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z5807 u56 56) u120 120),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7502,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z363,Z3684,Z363,Z363⟩,⟨(R u94 Z1141 94),Z5341,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1884,(R Z6764 u16 16),Z1884,Z1884⟩,Z2670⟩,⟨⟨Z509,Z4735,Z509,Z509⟩,⟨Z1349,(R (R Z5526 u23 23) u87 87),Z1349,Z1349⟩,⟨Z2056,(R Z7053 u16 16),Z2056,Z2056⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z820,(R (R Z4962 u56 56) u120 120),Z820,Z820⟩,⟨(R u94 Z1550 94),(R (R Z5659 u56 56) u120 120),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u107 Z2269 107),(R Z7339 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3522,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1027,(R (R Z5228 u23 23) u87 87),Z1027,Z1027⟩,⟨(R Z1755 u33 33),(R (R Z5859 u56 56) u120 120),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7628,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨(R (R Z1251 u87 87) u120 120),Z5363,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1956,Z6801,Z1956,Z1956⟩,(R u113 Z2720 113)⟩,⟨⟨(R u107 Z548 107),Z4786,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1391,(R (R (R (R Z5547 u23 23) u56 56) u87 87) u120 120),Z1391,Z1391⟩,⟨Z2086,(R Z7184 u16 16),Z2086,Z2086⟩,(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z931 u81 81),Z4986,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1576,(R (R Z5704 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R Z7373 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨(R (R Z1089 u81 81) u87 87),Z5256,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R u43 Z1792 43),(R Z6236 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),Z7744,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,⟨(R Z1301 u81 81),(R (R Z5418 u23 23) u87 87),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1988,(R Z6920 u16 16),Z1988,Z1988⟩,(R Z2781 u120 120)⟩,⟨⟨Z602,(R (R Z4820 u23 23) u87 87),Z602,Z602⟩,⟨Z1419,(R (R Z5575 u23 23) u87 87),Z1419,Z1419⟩,⟨Z2175,Z7227,Z2175,Z2175⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z165,Z3417,Z165,Z165⟩,⟨Z989,Z5023,Z989,Z989⟩,⟨Z1610,(R (R Z5748 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u45 Z2335 45),Z7421,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z330,Z3619,Z330,Z330⟩,⟨(R Z1117 u30 30),(R (R Z5294 u56 56) u120 120),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,(R u49 Z2578 49)⟩,⟨⟨(R u14 Z472 14),Z3863,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1330 u30 30),(R (R Z5505 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2028,Z6960,Z2028,Z2028⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z659 109),Z4857,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1445,Z5596,Z1445,Z1445⟩,⟨(R u43 Z2212 43),(R Z7299 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3153⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3236 u64 64),Z35,Z35⟩,⟨Z764,Z4943,Z764,Z764⟩,⟨(R u94 Z1494 94),Z5630,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2241 107),(R Z7324 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z192,Z3489,Z192,Z192⟩,⟨Z1009,(R (R Z5204 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u94 Z1663 94),(R (R Z5824 u56 56) u120 120),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R Z2457 u16 16),Z7568,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z372,Z3707,Z372,Z372⟩,⟨Z1215,Z5346,Z1215,Z1215⟩,⟨Z1888,(R Z6768 u16 16),Z1888,Z1888⟩,(R Z2678 u124 124)⟩,⟨⟨(R u43 Z516 43),Z4745,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1353,(R (R Z5531 u23 23) u87 87),Z1353,Z1353⟩,⟨Z2064,(R Z7057 u16 16),Z2064,Z2064⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z824 u78 78),(R (R Z4969 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 Z1558 94),(R (R Z5676 u56 56) u120 120),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u107 Z2275 107),(R Z7347 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3553,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z5233 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1770,(R (R Z5871 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z7641,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z391,Z3761,Z391,Z391⟩,⟨Z1255,Z5372,Z1255,Z1255⟩,⟨Z1968,(R Z6885 u16 16),Z1968,Z1968⟩,Z2734⟩,⟨⟨(R u107 Z557 107),(R (R Z4795 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,(R (R Z5553 u23 23) u87 87),Z1398,Z1398⟩,⟨(R Z2096 u120 120),Z7191,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4992,Z936,Z936⟩,⟨Z1584,Z5715,Z1584,Z1584⟩,⟨(R u109 Z2317 109),(R Z7383 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,Z3589,Z289,Z289⟩,⟨(R (R Z1094 u81 81) u87 87),Z5263,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),(R Z6244 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z414 1),Z3825,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R (R Z5429 u23 23) u87 87),Z1307,Z1307⟩,⟨Z1992,(R Z6925 u16 16),Z1992,Z1992⟩,(R Z2786 u120 120)⟩,⟨⟨Z612,(R (R Z4825 u23 23) u87 87),Z612,Z612⟩,⟨Z1425,(R (R Z5580 u23 23) u87 87),Z1425,Z1425⟩,⟨Z2179,Z7238,Z2179,Z2179⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨Z173,Z3434,Z173,Z173⟩,⟨Z993,(R (R Z5032 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1619 u87 87),Z5767,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7430,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z341,Z3635,Z341,Z341⟩,⟨Z1128,(R (R Z5308 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1866,Z6418,Z1866,Z1866⟩,(R u113 Z2603 113)⟩,⟨⟨(R u14 Z478 14),Z3873,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1336,(R (R Z5512 u23 23) u87 87),Z1336,Z1336⟩,⟨Z2035,Z6969,Z2035,Z2035⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z665 u78 78),Z4870,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1453,Z5600,Z1453,Z1453⟩,⟨(R u43 Z2221 43),(R Z7303 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u94 Z3191 94),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4894 u56 56) u120 120),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1464 u124 124),Z5607,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2226 107),(R Z7309 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z180,Z3454,Z180,Z180⟩,⟨Z998,Z5045,Z998,Z998⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5788,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z7445,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z351 u87 87),Z3656,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1133,(R (R Z5328 u23 23) u87 87),Z1133,Z1133⟩,⟨Z1875,Z6438,Z1875,Z1875⟩,(R u113 Z2616 113)⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,⟨Z1342,(R (R (R (R Z5517 u23 23) u56 56) u87 87) u120 120),Z1342,Z1342⟩,⟨Z2046,Z6980,Z2046,Z2046⟩,(R u60 Z2950 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,(R (R Z4952 u23 23) u87 87),Z776,Z776⟩,⟨(R u94 Z1499 94),(R (R Z5643 u56 56) u120 120),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2246 43),(R Z7330 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1020,(R (R Z5218 u56 56) u120 120),Z1020,Z1020⟩,⟨Z1668,Z5837,Z1668,Z1668⟩,⟨(R u128 Z2478 128),Z7584,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z380,Z3716,Z380,Z380⟩,⟨Z1238,Z5352,Z1238,Z1238⟩,⟨(R u109 Z1924 109),(R Z6777 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2700 49)⟩,⟨⟨(R u43 Z528 43),(R (R Z4770 u23 23) u87 87),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1364,(R (R Z5536 u23 23) u87 87),Z1364,Z1364⟩,⟨(R Z2075 u56 56),(R Z7175 u16 16),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨Z87,Z3324,Z87,Z87⟩,⟨Z883,(R (R (R (R Z4975 u23 23) u56 56) u87 87) u120 120),Z883,Z883⟩,⟨(R u94 (R Z1568 u78 78) 94),(R (R Z5694 u56 56) u120 120),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u45 Z2306 45),(R Z7354 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3561,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1036,Z5239,Z1036,Z1036⟩,⟨(R Z1778 u97 97),(R Z6170 u16 16),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2523 49),Z7650,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z396,Z3773,Z396,Z396⟩,⟨(R Z1278 u17 17),(R (R Z5393 u56 56) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1979,Z6906,Z1979,Z1979⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z586 u16 16),Z4804,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1410,(R (R (R (R Z5562 u23 23) u56 56) u87 87) u120 120),Z1410,Z1410⟩,⟨Z2102,Z7215,Z2102,Z2102⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨Z158,Z3384,Z158,Z158⟩,⟨Z970,Z5004,Z970,Z970⟩,⟨(R Z1598 u23 23),Z5731,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2327 109),Z7399,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3609,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1101,Z5275,Z1101,Z1101⟩,⟨Z1847,(R Z6253 u16 16),Z1847,Z1847⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1316,(R (R Z5450 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2006,Z6933,Z2006,Z2006⟩,Z2830⟩,⟨⟨Z617,Z4836,Z617,Z617⟩,⟨(R u60 Z1432 60),Z5588,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2202,Z7270,Z2202,Z2202⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u94 Z3200 94) 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R (R Z4923 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1479,Z5619,Z1479,Z1479⟩,⟨(R u107 Z2230 107),(R Z7315 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3460,Z185,Z185⟩,⟨Z1002,(R (R Z5053 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u94 Z1652 94),(R (R Z5798 u56 56) u120 120),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7451,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z356,Z3680,Z356,Z356⟩,⟨(R u94 Z1138 94),(R (R (R (R Z5336 u23 23) u56 56) u87 87) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1880,(R Z6715 u16 16),Z1880,Z1880⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z506 u78 78),Z3883,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1346 94),(R (R Z5522 u23 23) u87 87),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2051,Z6997,Z2051,Z2051⟩,(R u60 Z2961 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3306 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,Z4957,Z811,Z811⟩,⟨(R u94 Z1546 94),Z5652,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7336 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3506,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1024,(R (R Z5224 u23 23) u87 87),Z1024,Z1024⟩,⟨Z1742,(R (R Z5853 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z7595,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z384,Z3733,Z384,Z384⟩,⟨(R Z1248 u87 87),(R (R Z5359 u56 56) u120 120),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1943,Z6788,Z1943,Z1943⟩,(R u113 Z2714 113)⟩,⟨⟨(R u107 Z542 107),Z4782,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1385,(R (R Z5541 u23 23) u87 87),Z1385,Z1385⟩,⟨Z2080,(R Z7181 u16 16),Z2080,Z2080⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z907 u17 17),Z4981,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1572,Z5700,Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z7358 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3570,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1041,Z5246,Z1041,Z1041⟩,⟨(R Z1782 u97 97),Z6186,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2527 49),Z7683,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z400,Z3799,Z400,Z400⟩,⟨Z1286,Z5410,Z1286,Z1286⟩,⟨Z1984,(R Z6917 u16 16),Z1984,Z1984⟩,Z2770⟩,⟨⟨(R Z590 u16 16),(R (R Z4815 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1414,(R (R Z5571 u23 23) u87 87),Z1414,Z1414⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7222,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨Z162,Z3394,Z162,Z162⟩,⟨(R (R Z985 u81 81) u87 87),Z5011,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1604,(R (R Z5743 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u45 Z2332 45),Z7412,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3615,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1108,Z5285,Z1108,Z1108⟩,⟨Z1853,Z6298,Z1853,Z1853⟩,Z2575⟩,⟨⟨(R u14 Z466 14),Z3860,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1323,Z5475,Z1323,Z1323⟩,⟨Z2021,Z6942,Z2021,Z2021⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4847,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1441,Z5592,Z1441,Z1441⟩,⟨Z2206,(R Z7295 u16 16),Z2206,Z2206⟩,(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z750,Z4935,Z750,Z750⟩,⟨(R Z1490 u30 30),Z5624,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2238 107),(R Z7320 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z189,Z3465,Z189,Z189⟩,⟨Z1006,Z5197,Z1006,Z1006⟩,⟨(R u128 Z1658 128),(R (R Z5812 u56 56) u120 120),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7507,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z365,Z3688,Z365,Z365⟩,⟨Z1144,Z5342,Z1144,Z1144⟩,⟨Z1885,(R Z6765 u16 16),Z1885,Z1885⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z510 u78 78),Z4736,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1350 94),(R (R Z5527 u23 23) u87 87),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2058,(R Z7054 u16 16),Z2058,Z2058⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 (R Z3314 u120 120) 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z821,(R (R Z4966 u23 23) u87 87),Z821,Z821⟩,⟨(R u94 Z1552 94),Z5661,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u107 Z2270 107),(R Z7341 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1028,(R (R Z5229 u23 23) u87 87),Z1028,Z1028⟩,⟨(R Z1756 u33 33),Z5862,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2506 113),Z7633,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z388,Z3758,Z388,Z388⟩,⟨(R (R Z1252 u87 87) u120 120),Z5368,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1962,Z6819,Z1962,Z1962⟩,(R u113 Z2725 113)⟩,⟨⟨(R u107 Z551 107),Z4791,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,(R (R Z5549 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2088,(R Z7186 u16 16),Z2088,Z2088⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3353,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z932 u81 81),(R (R Z4987 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1578,Z5707,Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R Z7378 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z283,Z3578,Z283,Z283⟩,⟨(R (R Z1090 u81 81) u87 87),Z5257,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u107 Z1815 107),(R Z6238 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z7755,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z404,Z3817,Z404,Z404⟩,⟨(R Z1304 u81 81),(R (R Z5419 u23 23) u87 87),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1989,(R Z6921 u16 16),Z1989,Z1989⟩,(R Z2782 u120 120)⟩,⟨⟨Z603,(R (R Z4821 u23 23) u87 87),Z603,Z603⟩,⟨(R u60 Z1420 60),(R (R Z5576 u23 23) u87 87),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2176,Z7228,Z2176,Z2176⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨Z166,Z3418,Z166,Z166⟩,⟨Z990,(R (R Z5025 u56 56) u120 120),Z990,Z990⟩,⟨Z1611,(R (R Z5749 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7423,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z331,Z3620,Z331,Z331⟩,⟨Z1124,(R (R Z5303 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1862,Z6402,Z1862,Z1862⟩,(R u49 Z2579 49)⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨(R Z1333 u30 30),(R (R Z5509 u23 23) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2029,Z6961,Z2029,Z2029⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z660 109),Z4858,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨(R u43 Z2213 43),(R Z7300 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u128 Z3238 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z772,Z4944,Z772,Z772⟩,⟨(R u94 Z1495 94),(R (R Z5634 u56 56) u120 120),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨Z2242,(R Z7325 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z193,Z3491,Z193,Z193⟩,⟨Z1016,Z5206,Z1016,Z1016⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R Z5828 u56 56) u120 120),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7571,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z3708,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1218,Z5347,Z1218,Z1218⟩,⟨Z1889,(R Z6769 u16 16),Z1889,Z1889⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z4747 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1357,(R (R Z5532 u23 23) u87 87),Z1357,Z1357⟩,⟨Z2067,(R Z7058 u16 16),Z2067,Z2067⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z825 u78 78),(R (R Z4970 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u94 Z1560 94),Z5682,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2277 107),(R Z7348 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z244,Z3555,Z244,Z244⟩,⟨Z1032,(R (R Z5234 u23 23) u87 87),Z1032,Z1032⟩,⟨Z1771,Z5903,Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z7644,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z392,Z3762,Z392,Z392⟩,⟨Z1266,Z5377,Z1266,Z1266⟩,⟨Z1970,(R Z6901 u16 16),Z1970,Z1970⟩,Z2742⟩,⟨⟨(R u107 Z558 107),Z4797,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1404,(R (R Z5554 u23 23) u87 87),Z1404,Z1404⟩,⟨(R Z2098 u120 120),Z7192,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z957 u17 17) u23 23),(R (R Z4998 u56 56) u120 120),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1585,(R (R Z5721 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2322 109),(R Z7386 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3591,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R (R Z5264 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u107 Z1828 107),(R Z6246 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1309,(R (R Z5430 u23 23) u87 87),Z1309,Z1309⟩,⟨Z1993,(R Z6926 u16 16),Z1993,Z1993⟩,Z2787⟩,⟨⟨Z613,Z4826,Z613,Z613⟩,⟨(R u60 Z1426 60),(R (R (R (R Z5582 u23 23) u56 56) u87 87) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2196,Z7244,Z2196,Z2196⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z175,Z3437,Z175,Z175⟩,⟨Z994,Z5034,Z994,Z994⟩,⟨(R Z1620 u87 87),(R (R Z5770 u56 56) u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2356 109),Z7432,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z344,Z3637,Z344,Z344⟩,⟨(R u94 Z1129 94),(R (R Z5309 u56 56) u120 120),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1867,Z6422,Z1867,Z1867⟩,(R u113 Z2604 113)⟩,⟨⟨Z483,Z3874,Z483,Z483⟩,⟨Z1337,(R (R Z5513 u23 23) u87 87),Z1337,Z1337⟩,⟨Z2038,Z6971,Z2038,Z2038⟩,(R u113 Z2937 113)⟩,⟨⟨(R u14 Z676 14),(R (R Z4872 u56 56) u120 120),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1456,Z5601,Z1456,Z1456⟩,⟨(R u43 Z2222 43),(R Z7304 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3195 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u14 Z696 14) u30 30),(R (R Z4899 u56 56) u120 120),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1465 u124 124),Z5616,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2227 107),(R Z7310 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z181,Z3455,Z181,Z181⟩,⟨Z999,(R (R Z5047 u56 56) u120 120),Z999,Z999⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5790,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z7446,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z352 u87 87),Z3672,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 Z1135 94),(R (R Z5329 u23 23) u87 87),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1876,Z6442,Z1876,Z1876⟩,(R u113 Z2617 113)⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,⟨Z1343,(R (R Z5519 u23 23) u87 87),Z1343,Z1343⟩,⟨Z2048,Z6986,Z2048,Z2048⟩,(R u60 Z2957 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3293 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4953,Z808,Z808⟩,⟨(R u94 Z1500 94),Z5645,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2247 43),(R Z7332 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3500,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1021,Z5221,Z1021,Z1021⟩,⟨(R u128 Z1669 128),(R (R Z5843 u56 56) u120 120),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u128 Z2480 128),Z7586,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z381,Z3719,Z381,Z381⟩,⟨Z1239,Z5353,Z1239,Z1239⟩,⟨(R u109 Z1925 109),Z6779,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u43 Z530 43),Z4771,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1365,(R (R Z5537 u23 23) u87 87),Z1365,Z1365⟩,⟨Z2076,(R Z7176 u16 16),Z2076,Z2076⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z904 u17 17),(R (R Z4977 u23 23) u87 87),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5696,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2307 45),(R Z7355 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3564,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1037,Z5241,Z1037,Z1037⟩,⟨(R Z1779 u97 97),(R Z6172 u16 16),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2524 49),Z7669,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z397,Z3774,Z397,Z397⟩,⟨(R Z1279 u17 17),(R (R Z5399 u56 56) u120 120),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1981,Z6907,Z1981,Z1981⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z587 u16 16),Z4805,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1411,(R (R Z5564 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7216,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨Z159,Z3385,Z159,Z159⟩,⟨Z971,Z5007,Z971,Z971⟩,⟨Z1599,(R (R Z5734 u56 56) u120 120),Z1599,Z1599⟩,⟨(R u109 Z2328 109),Z7401,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3610,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1102,Z5276,Z1102,Z1102⟩,⟨Z1849,(R Z6278 u16 16),Z1849,Z1849⟩,(R u113 Z2556 113)⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1317,(R (R Z5460 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2017,Z6934,Z2017,Z2017⟩,(R Z2834 u120 120)⟩,⟨⟨Z618,Z4837,Z618,Z618⟩,⟨(R u60 Z1433 60),Z5589,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2203,Z7276,Z2203,Z2203⟩,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u94 Z3202 94),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4924,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1487 u30 30),Z5620,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2232 107),(R Z7316 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3462,Z186,Z186⟩,⟨Z1003,(R (R Z5194 u23 23) u87 87),Z1003,Z1003⟩,⟨(R u94 Z1653 94),(R (R Z5803 u56 56) u120 120),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7472,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z359,Z3682,Z359,Z359⟩,⟨(R u94 Z1139 94),(R (R Z5339 u23 23) u87 87),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1882,(R Z6732 u16 16),Z1882,Z1882⟩,(R Z2651 u56 56)⟩,⟨⟨(R Z507 u78 78),Z3885,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1347,(R (R Z5523 u23 23) u87 87),Z1347,Z1347⟩,⟨Z2053,Z7010,Z2053,Z2053⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z812,Z4958,Z812,Z812⟩,⟨(R u94 Z1547 94),Z5653,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u43 Z2251 43),(R Z7337 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3517,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R (R Z5225 u23 23) u87 87),Z1025,Z1025⟩,⟨(R Z1752 u33 33),Z5855,(R Z1752 u33 33),(R Z1752 u33 33)⟩,⟨(R u49 Z2495 49),Z7614,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z385,Z3735,Z385,Z385⟩,⟨(R (R Z1249 u87 87) u120 120),Z5361,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1953,Z6794,Z1953,Z1953⟩,(R u113 Z2718 113)⟩,⟨⟨(R u107 Z545 107),Z4783,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1388,(R (R Z5543 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2082,(R Z7182 u16 16),Z2082,Z2082⟩,(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z908 u17 17),Z4982,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1573,Z5701,Z1573,Z1573⟩,⟨(R u45 Z2311 45),(R Z7360 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z270,Z3572,Z270,Z270⟩,⟨(R (R Z1065 u17 17) u23 23),Z5248,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1784,Z6226,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z7693,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z401,Z3800,Z401,Z401⟩,⟨Z1292,(R (R Z5413 u56 56) u120 120),Z1292,Z1292⟩,⟨Z1985,(R Z6918 u16 16),Z1985,Z1985⟩,Z2777⟩,⟨⟨(R Z591 u16 16),(R (R Z4817 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,(R (R Z5572 u23 23) u87 87),Z1416,Z1416⟩,⟨Z2155,Z7223,Z2155,Z2155⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨Z163,Z3399,Z163,Z163⟩,⟨(R Z986 u81 81),Z5020,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1605,Z5745,Z1605,Z1605⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7413,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3616,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1111,(R (R Z5288 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1856,Z6322,Z1856,Z1856⟩,(R u49 Z2576 49)⟩,⟨⟨(R u14 Z470 14),Z3861,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1327,(R (R Z5477 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2022,Z6944,Z2022,Z2022⟩,(R Z2839 u87 87)⟩,⟨⟨(R u45 Z634 45),Z4848,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1442,Z5593,Z1442,Z1442⟩,⟨(R u43 Z2210 43),(R Z7296 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3232 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z752,Z4936,Z752,Z752⟩,⟨(R Z1491 u30 30),Z5626,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2239 107),(R Z7321 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z190,Z3467,Z190,Z190⟩,⟨Z1007,Z5198,Z1007,Z1007⟩,⟨Z1659,(R (R Z5813 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7526,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z366,Z3691,Z366,Z366⟩,⟨Z1201,Z5343,Z1201,Z1201⟩,⟨Z1886,(R Z6766 u16 16),Z1886,Z1886⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R Z511 u78 78),(R (R Z4737 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1351 94),(R (R (R (R Z5528 u23 23) u56 56) u87 87) u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2060,(R Z7055 u16 16),Z2060,Z2060⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z822,(R (R Z4967 u23 23) u87 87),Z822,Z822⟩,⟨(R u94 Z1554 94),Z5662,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2272 107),(R Z7343 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1029,(R (R Z5230 u23 23) u87 87),Z1029,Z1029⟩,⟨Z1768,(R (R Z5864 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z7637,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z389,Z3759,Z389,Z389⟩,⟨(R Z1253 u120 120),(R (R Z5369 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1964,Z6824,Z1964,Z1964⟩,(R u113 Z2726 113)⟩,⟨⟨(R u107 Z554 107),Z4793,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,(R (R Z5550 u23 23) u87 87),Z1395,Z1395⟩,⟨Z2090,Z7189,Z2090,Z2090⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z933 u81 81),Z4989,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1579,Z5711,Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R Z7379 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z285,Z3581,Z285,Z285⟩,⟨(R (R Z1091 u81 81) u87 87),Z5258,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u107 Z1818 107),(R Z6240 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z7759,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z405,Z3818,Z405,Z405⟩,⟨(R Z1305 u81 81),(R (R Z5423 u23 23) u87 87),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1990,(R Z6922 u16 16),Z1990,Z1990⟩,(R Z2784 u120 120)⟩,⟨⟨Z605,(R (R (R (R Z4822 u23 23) u56 56) u87 87) u120 120),Z605,Z605⟩,⟨(R u60 Z1422 60),(R (R (R (R Z5577 u23 23) u56 56) u87 87) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2177,Z7234,Z2177,Z2177⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨Z167,Z3432,Z167,Z167⟩,⟨Z991,Z5029,Z991,Z991⟩,⟨Z1614,(R (R Z5757 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u45 Z2337 45),Z7424,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z333,Z3632,Z333,Z333⟩,⟨(R u94 Z1126 94),Z5305,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1863,Z6406,Z1863,Z1863⟩,(R u49 Z2588 49)⟩,⟨⟨(R u14 Z476 14),Z3866,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u94 Z1334 94),(R (R Z5510 u23 23) u87 87),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2032,Z6964,Z2032,Z2032⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z663 109),Z4860,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1450,Z5598,Z1450,Z1450⟩,⟨(R u43 Z2214 43),(R Z7301 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u128 Z3241 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z773,Z4946,Z773,Z773⟩,⟨(R u94 Z1496 94),Z5638,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2243 43),(R Z7326 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z194,Z3493,Z194,Z194⟩,⟨Z1017,Z5207,Z1017,Z1017⟩,⟨(R u94 Z1665 94),Z5830,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7574,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z3710,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5348 u56 56) u120 120),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1890,(R Z6773 u16 16),Z1890,Z1890⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u43 Z521 43),Z4749,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1360,(R (R Z5533 u23 23) u87 87),Z1360,Z1360⟩,⟨(R Z2070 u56 56),(R Z7066 u16 16),(R Z2070 u56 56),(R Z2070 u56 56)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z826 u78 78),(R (R Z4971 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u94 Z1563 94),(R (R Z5683 u56 56) u120 120),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R Z2294 u124 124),(R Z7349 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z247,Z3557,Z247,Z247⟩,⟨Z1033,Z5235,Z1033,Z1033⟩,⟨Z1772,Z5978,Z1772,Z1772⟩,⟨(R u113 Z2515 113),Z7646,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z393,Z3763,Z393,Z393⟩,⟨Z1267,Z5384,Z1267,Z1267⟩,⟨Z1972,Z6902,Z1972,Z1972⟩,Z2751⟩,⟨⟨Z565,(R (R Z4799 u23 23) u87 87),Z565,Z565⟩,⟨Z1407,(R (R (R (R Z5555 u23 23) u56 56) u87 87) u120 120),Z1407,Z1407⟩,⟨(R Z2099 u120 120),Z7195,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z5000,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1588,Z5723,Z1588,Z1588⟩,⟨(R u109 Z2323 109),(R Z7388 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3593,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,Z5266,Z1096,Z1096⟩,⟨(R Z1833 u97 97),(R Z6248 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1310,Z5435,Z1310,Z1310⟩,⟨Z1994,(R Z6927 u16 16),Z1994,Z1994⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z614,Z4827,Z614,Z614⟩,⟨(R u60 Z1428 60),(R (R (R (R Z5583 u23 23) u56 56) u87 87) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2199,Z7246,Z2199,Z2199⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨Z176,Z3439,Z176,Z176⟩,⟨Z995,(R (R Z5038 u56 56) u120 120),Z995,Z995⟩,⟨(R Z1622 u87 87),Z5777,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2357 109),Z7434,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3639,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u94 Z1130 94),Z5312,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1869,Z6426,Z1869,Z1869⟩,(R u113 Z2605 113)⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨(R u94 Z1338 94),(R (R Z5514 u23 23) u87 87),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2041,Z6972,Z2041,Z2041⟩,Z2942⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4874,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R Z1461 u124 124),Z5603,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u43 Z2223 43),(R Z7305 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29311 ok29311)
