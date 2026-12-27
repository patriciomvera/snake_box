import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s14662 : Store4 := (node (node (node (node (node (lf 90119) (lf 7822338331541218279556) (lf 16040911055) (lf 123154966773776)) (node (lf 918828891447050372) (lf 53331750412305) (lf 1139548161054703836) (lf 116559507521576)) (node (lf 7969822186296669536392) (lf 9076798002143725928598) (lf 3522881) (lf 13422805064)) (node (lf 1368207) (lf 942183) (lf 10939924496) (lf 1368207))) (node (node (lf 10000375941) (lf 128107132035269) (lf 141303419347121) (lf 131951596797976)) (node (lf 26939175854089) (lf 132505178595529) (lf 3326211) (lf 14228488276)) (node (lf 1288081172555055118) (lf 761883) (lf 3490127) (lf 131956428636256)) (node (lf 1466419) (lf 15369543845) (lf 1409059) (lf 1466419))) (node (node (lf 110511187370119) (lf 13893197963) (lf 13724936101522781798452) (lf 524316)) (node (lf 7748434236364146507923) (lf 696403) (lf 3490077) (lf 112155286831162)) (node (lf 125906229469349) (lf 6510321693) (lf 3162467) (lf 792724804620124198)) (node (lf 1107986675349635222) (lf 1080992019110461608) (lf 14227767363) (lf 1107986675349635222))) (node (node (lf 7453250302387237781643) (lf 100949364644900102929432590) (lf 2023655) (lf 13422362654)) (node (lf 2080579607) (lf 729171) (lf 3162419) (lf 109959619084352)) (node (lf 8560118009301034107016) (lf 778271) (lf 3219847) (lf 17181311024)) (node (lf 175926222979120) (lf 139104396091597) (lf 83572547584016) (lf 175926222979120)))) (node (node (node (lf 1204357) (lf 13893181639) (lf 62129856946257) (lf 10200776728)) (node (lf 43432789811215) (lf 62128917192781) (lf 1720444884563640414) (lf 11275321384)) (node (lf 2080595987) (lf 5973385241) (lf 3408201) (lf 131955086458956)) (node (lf 62126769446953) (lf 1990885) (lf 10201096216) (lf 62126769446953))) (node (node (lf 13221666949) (lf 8560226109437932765320) (lf 9445818463007429755056) (lf 245788)) (node (lf 10035389090457605750792) (lf 132505178595473) (lf 3211535) (lf 1409150)) (node (lf 15033704600) (lf 104576584825608356753915930) (lf 3539285) (lf 16107159664)) (node (lf 1482805) (lf 16577781927) (lf 12080021539) (lf 1482805))) (node (node (lf 110511187435657) (lf 100344237589254090412032012) (lf 139104664461525) (lf 14227767324)) (node (lf 46731190542357) (lf 1728659) (lf 3440927) (lf 524346)) (node (lf 1384615) (lf 8389369933) (lf 3195245) (lf 1071953479075741744)) (node (lf 35737953443865) (lf 7449976939) (lf 15033172035) (lf 35737953443865))) (node (node (lf 15944059559941) (lf 8781650092566125297806) (lf 8389615675) (lf 15033171998)) (node (lf 1237139) (lf 974931) (lf 3211577) (lf 1135019264605519936)) (node (lf 1053936882281627786) (lf 53332555800657) (lf 3441021) (lf 127557308317776)) (node (lf 614467) (lf 139104127590573) (lf 9663922192) (lf 614467)))) (node (node (node (lf 1597579) (lf 13893165191) (lf 62129856716849) (lf 98966247473176)) (node (lf 9731956871) (lf 53331750363153) (lf 17248944352) (lf 116559775957050)) (node (lf 15944730714125) (lf 15101272277) (lf 3375437) (lf 123159127523406)) (node (lf 11879686313) (lf 1990851) (lf 1335324) (lf 11879686313))) (node (node (lf 13355786375) (lf 5302231115) (lf 16443662515) (lf 11543199772)) (node (lf 97316511015049) (lf 132506252353741) (lf 3293461) (lf 112162266251316)) (node (lf 352291) (lf 1728715) (lf 3539291) (lf 2097235)) (node (lf 64325255864341) (lf 62129453998121) (lf 548922) (lf 64325255864341))) (node (node (lf 7379454313395251101828) (lf 8707800064226900869260) (lf 1135041812513980628) (lf 1032220)) (node (lf 99516071190675) (lf 102762089264516544363790356) (lf 3178789) (lf 14227767354)) (node (lf 31339370061833) (lf 15101305037) (lf 3457393) (lf 2097312)) (node (lf 12416524441) (lf 7181262891) (lf 16912769148) (lf 12416524441))) (node (node (lf 112709673787531) (lf 44535523156041) (lf 2072701) (lf 11544100904)) (node (lf 10330573011789929414664) (lf 581655) (lf 3506491) (lf 16107044928)) (node (lf 1062946280693907620) (lf 1585320401457315920) (lf 3359103) (lf 129757942218856)) (node (lf 1613893) (lf 69826572574823) (lf 11543904272) (lf 1613893)))) (node (node (node (lf 1409392645) (lf 99135164195684672269221896) (lf 13577312605488242360368) (lf 113259898847256)) (node (lf 1187857) (lf 123709085573325) (lf 3227907) (lf 927853684967718988)) (node (lf 1279072873654468620) (lf 15101272217) (lf 3359055) (lf 123159530176596)) (node (lf 16174686377) (lf 16443580645) (lf 1335326) (lf 16174686377))) (node (node (lf 40134926016521) (lf 13893214411) (lf 68727329415221) (lf 8456192028)) (node (lf 7674638256168252850312) (lf 123709085524113) (lf 3375389) (lf 131953475846196)) (node (lf 10773348927599102173218) (lf 1810525) (lf 3440993) (lf 114358605185036)) (node (lf 1098979476296319124) (lf 132506789388457) (lf 13423370312) (lf 1098979476296319124))) (node (node (lf 2885804043) (lf 61028331806735) (lf 2023543) (lf 12080021534)) (node (lf 117108257235077) (lf 8117540287063797563540) (lf 3195179) (lf 1032250)) (node (lf 6789194545579406164104) (lf 16980353229) (lf 3277173) (lf 1153018272636338212)) (node (lf 11585104749883086422042) (lf 68727060930637) (lf 1335422) (lf 11585104749883086422042))) (node (node (lf 112711552835717) (lf 53331750412361) (lf 1711436585663037532) (lf 11274813480)) (node (lf 88520954912905) (lf 1777815) (lf 3408193) (lf 116561655005256)) (node (lf 1062946280693858444) (lf 9445746397716005191840) (lf 3506559) (lf 17181802604)) (node (lf 125907840344261) (lf 16175194347) (lf 9664200720) (lf 125907840344261))))) (node (node (node (node (lf 155659) (lf 8412634141899923931268) (lf 1080995317913796814) (lf 131951059927056)) (node (lf 918828891648401540) (lf 62127843434513) (lf 1153060609204256988) (lf 123156577386536)) (node (lf 7969822190145161576584) (lf 1777753) (lf 3547567) (lf 113263388508236)) (node (lf 1071953479747289230) (lf 106994141370981130044981282) (lf 9664225296) (lf 1071953479747289230))) (node (node (lf 11074117765) (lf 128106595131529) (lf 141303419117745) (lf 138548666662936)) (node (lf 44533509398543) (lf 114912858284177) (lf 3514795) (lf 15033794656)) (node (lf 1288081172555022350) (lf 1007691) (lf 3375445) (lf 138553498501216)) (node (lf 11289920812058490978322) (lf 7449927719) (lf 1409187) (lf 11289920812058490978322))) (node (node (lf 84122371432581) (lf 59928551710789) (lf 13724904574675183108148) (lf 13422362652)) (node (lf 1220629) (lf 1745107) (lf 3522845) (lf 113254932676666)) (node (lf 99517413499013) (lf 6241820749) (lf 3228003) (lf 11812470832)) (node (lf 1515577) (lf 1049465172316979368) (lf 14228676692) (lf 1515577))) (node (node (lf 1155085) (lf 100949364644899552838074382) (lf 2056315) (lf 13690830878)) (node (lf 2080563219) (lf 974937) (lf 3227955) (lf 927853678659469376)) (node (lf 1400875) (lf 1843423) (lf 3375485) (lf 17181376568)) (node (lf 175926222979120) (lf 139104396091565) (lf 79169132396560) (lf 175926222979120)))) (node (node (node (lf 1335429) (lf 15503794375) (lf 62129856946225) (lf 10200793112)) (node (lf 43432789794823) (lf 53331750395921) (lf 14093884496544902529118) (lf 12081004596)) (node (lf 2080595979) (lf 6510288969) (lf 3424585) (lf 138552156323916)) (node (lf 62125695639569) (lf 1876163) (lf 13087473688) (lf 62125695639569))) (node (node (lf 13221798021) (lf 8560262142083443769480) (lf 8255348851) (lf 92363272028188)) (node (lf 10035389090457605734408) (lf 123709085556937) (lf 3244303) (lf 12080070708)) (node (lf 15033704592) (lf 1810635) (lf 3359067) (lf 16912466044)) (node (lf 31339638579221) (lf 15503777959) (lf 12080144436) (lf 31339638579221))) (node (node (lf 110512261177481) (lf 100344827939109294114947084) (lf 139104664461493) (lf 15033171996)) (node (lf 46731190509573) (lf 1744981) (lf 3473695) (lf 13422362682)) (node (lf 11342766215) (lf 6241755165) (lf 3285391) (lf 15570567272)) (node (lf 1405154423310975000) (lf 7315742795) (lf 15033983072) (lf 1405154423310975000))) (node (node (lf 42333143965709) (lf 8781650092566125265038) (lf 8523833403) (lf 16107044894)) (node (lf 1237127) (lf 679959) (lf 3309881) (lf 13825065024)) (node (lf 95119232770189) (lf 12986944728738600517712) (lf 3473789) (lf 129756331606096)) (node (lf 1614019) (lf 139104127393965) (lf 756683906530738192) (lf 1614019)))) (node (node (node (lf 1597587) (lf 8486430125394151096454) (lf 62129722695761) (lf 10201022488)) (node (lf 13892722831) (lf 62127843385361) (lf 141304157569248) (lf 1409082)) (node (lf 1279038238836817932) (lf 14564368585) (lf 3391821) (lf 131955220676686)) (node (lf 11879686289) (lf 8929278100447367282850) (lf 548892) (lf 11879686289))) (node (node (lf 1122313) (lf 5167996939) (lf 9224480056519836713138) (lf 1409052)) (node (lf 88520417976457) (lf 123709085556881) (lf 3375385) (lf 113261777895476)) (node (lf 417827) (lf 2056403) (lf 3318163) (lf 114358336749576)) (node (lf 134702322458773) (lf 132506789404873) (lf 1597498) (lf 134702322458773))) (node (node (lf 1006739467) (lf 8707854109071898132620) (lf 1135041812513980596) (lf 92363272028190)) (node (lf 117108257235091) (lf 102762974726248130400632852) (lf 3162407) (lf 15033172026)) (node (lf 57728186064937) (lf 16980386013) (lf 3482023) (lf 1062977066146562152)) (node (lf 101716973658265) (lf 16040943819) (lf 16912449603) (lf 101716973658265))) (node (node (lf 95117487743109) (lf 53331750412365) (lf 1711436586065756268) (lf 92363272175656)) (node (lf 10330573028832560988180) (lf 974871) (lf 3522875) (lf 16912449600)) (node (lf 8707655931444491223180) (lf 141302345375905) (lf 3383707) (lf 130857453863016)) (node (lf 46734412161093) (lf 69826572574799) (lf 98965710602256) (lf 46734412161093)))) (node (node (node (lf 9463472261) (lf 99135754527527676485877768) (lf 141303419363565) (lf 116558433779736)) (node (lf 9346855575561) (lf 132505178595533) (lf 3252619) (lf 1080976072298594380)) (node (lf 1279072873654419468) (lf 14564270233) (lf 3408207) (lf 131955623329876)) (node (lf 16174686353) (lf 15638241477) (lf 548894) (lf 16174686353))) (node (node (lf 40134926082057) (lf 15772262603) (lf 68727329300565) (lf 109955995140124)) (node (lf 1543675923) (lf 132505178546321) (lf 3391773) (lf 138550545711156)) (node (lf 99517413531813) (lf 6510321749) (lf 3490145) (lf 1153029266142167052)) (node (lf 1098979476296204436) (lf 128108474212521) (lf 13691805772) (lf 1098979476296204436))) (node (node (lf 5033517067) (lf 100949364644900102929465414) (lf 8523800691) (lf 475166)) (node (lf 117110136316053) (lf 9003002018649834406036) (lf 3244331) (lf 918844280247222336)) (node (lf 8560118009301034123428) (lf 794719) (lf 3252619) (lf 17181229094)) (node (lf 175926222979120) (lf 13429734148749317144652) (lf 1032259) (lf 175926222979120))) (node (node (lf 774698310208405636) (lf 62127843434569) (lf 141304224719085) (lf 1134999473396121640)) (node (lf 101715631349897) (lf 2023623) (lf 3440961) (lf 123158724870216)) (node (lf 1450155) (lf 9445746397716005126304) (lf 3539327) (lf 1153035866970128452)) (node (lf 125908377215173) (lf 16175194343) (lf 112159850332176) (lf 125908377215173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412670170696942895236) (lf 1974385) (lf 138548129792016)) (node (lf 1171471) (lf 62127843418185) (lf 1720444884832141406) (lf 131952670539816)) (node (lf 2080612379) (lf 6510288981) (lf 3260741) (lf 116561923440716)) (node (lf 1450033) (lf 1892581) (lf 13087408144) (lf 1450033))) (node (node (lf 13221601413) (lf 8560262142083443769540) (lf 9445818464107210014896) (lf 10201579544)) (node (lf 44533509398541) (lf 132506252353743) (lf 3178765) (lf 16107536496)) (node (lf 123705863905425) (lf 614427) (lf 3391829) (lf 15033417824)) (node (lf 12148170899) (lf 16577798375) (lf 1409091) (lf 12148170899))) (node (node (lf 92919001325701) (lf 59928551710733) (lf 139104664576213) (lf 13690830876)) (node (lf 46731190509587) (lf 1728707) (lf 3359007) (lf 116553870213178)) (node (lf 1324114368224616482) (lf 8389369941) (lf 3309923) (lf 1044931881311469616)) (node (lf 35737953542185) (lf 1080992019110232232) (lf 15033172003) (lf 35737953542185))) (node (node (lf 15944059559947) (lf 8781650092566125297862) (lf 8523849851) (lf 13825064990)) (node (lf 2080563207) (lf 729111) (lf 3309875) (lf 1080976068271767616)) (node (lf 1342130965958639626) (lf 1827023) (lf 3391869) (lf 114362363281476)) (node (lf 1597507) (lf 132507057627309) (lf 900799095143366672) (lf 1597507)))) (node (node (node (lf 1597573) (lf 13490512007) (lf 62129856913489) (lf 92369177608216)) (node (lf 9961593089371192508422) (lf 62127843418129) (lf 141304224686305) (lf 109962706092090)) (node (lf 3959676955) (lf 6510288921) (lf 3244363) (lf 13691240524)) (node (lf 62126769446929) (lf 1892547) (lf 13087637532) (lf 62126769446929))) (node (node (lf 1006706695) (lf 8560262142083443753096) (lf 7852679219) (lf 11274616860)) (node (lf 79724190736521) (lf 132505178579145) (lf 3375377) (lf 12080119860)) (node (lf 303139) (lf 2056413) (lf 3391835) (lf 9127485448)) (node (lf 64325255864371) (lf 1908841) (lf 13087703092) (lf 64325255864371))) (node (node (lf 110512261243017) (lf 8707854109071898132676) (lf 139104664330421) (lf 16107044892)) (node (lf 46732801187861) (lf 64327135043605) (lf 3490079) (lf 13690830906)) (node (lf 1368199) (lf 8389369885) (lf 3342703) (lf 15839002732)) (node (lf 12416622761) (lf 7315742763) (lf 16107724912) (lf 12416622761))) (node (node (lf 9887797105876965343236) (lf 8781650092016033906830) (lf 16980599027) (lf 16912449566)) (node (lf 1253401) (lf 778263) (lf 3359035) (lf 14227767360)) (node (lf 130303739076749) (lf 1585320401457348696) (lf 3506557) (lf 130855843250256)) (node (lf 1630403) (lf 1957999) (lf 92368640737296) (lf 1630403)))) (node (node (node (lf 7158066364012550996100) (lf 1646665) (lf 62129722695729) (lf 10201071640)) (node (lf 13892706443) (lf 62128917192721) (lf 3162371) (lf 1409088)) (node (lf 10478164980977407000588) (lf 14564368537) (lf 3457357) (lf 138552290541646)) (node (lf 16174686381) (lf 7852630117) (lf 1597468) (lf 16174686381))) (node (node (lf 40133315338247) (lf 7181295691) (lf 2007157) (lf 12080021532)) (node (lf 7674638247921714299016) (lf 132505178579089) (lf 3408153) (lf 116560312827956)) (node (lf 1351843) (lf 2056395) (lf 3375457) (lf 78074720927756)) (node (lf 828761849185206420) (lf 132506789404841) (lf 1335360) (lf 828761849185206420))) (node (node (lf 2885787659) (lf 8707854107422429315212) (lf 1135041812513849524) (lf 11274616862)) (node (lf 117110136283283) (lf 102762974726246480931749908) (lf 3326247) (lf 16107044922)) (node (lf 128105521160357) (lf 14832804045) (lf 3506545) (lf 1071984265401319528)) (node (lf 1414197357163462682) (lf 1941613) (lf 16913031292) (lf 1414197357163462682))) (node (node (lf 112709673787525) (lf 62127843434573) (lf 1711436586065756252) (lf 11274764328)) (node (lf 10330573028832560988168) (lf 1777863) (lf 3350935) (lf 1032256)) (node (lf 1062946280693907596) (lf 9445746397716005191888) (lf 3408255) (lf 17181769832)) (node (lf 97926681079912863791333380) (lf 13503521126143666995278) (lf 9664151568) (lf 97926681079912863791333380)))) (node (node (node (lf 10000343173) (lf 99135754527527676485861384) (lf 141303419347177) (lf 9298113859841822457880)) (node (lf 26939175854093) (lf 114912858316945) (lf 3293443) (lf 13691617356)) (node (lf 10551960965571011592206) (lf 761931) (lf 3440975) (lf 138552693194836)) (node (lf 97318390276241) (lf 15906676933) (lf 1597470) (lf 97318390276241))) (node (node (lf 84122371432583) (lf 13758980235) (lf 68727329300533) (lf 112155286831132)) (node (lf 3422724115) (lf 132506252353681) (lf 3440925) (lf 12080627764)) (node (lf 125905692598437) (lf 6510321741) (lf 3514795) (lf 96766553096206)) (node (lf 1368215) (lf 132506789159081) (lf 13826023502) (lf 1368215))) (node (node (lf 9597722763) (lf 100948774286038799349235726) (lf 8523800679) (lf 109955995140126)) (node (lf 117110136283269) (lf 9002984002601856041108) (lf 3309867) (lf 13422362688)) (node (lf 8560081976655523119240) (lf 778319) (lf 3449251) (lf 114360618450986)) (node (lf 21475369016) (lf 139104127639757) (lf 1597566) (lf 21475369016))) (node (node (lf 918813498284261508) (lf 44535523123217) (lf 1153060609606975724) (lf 92367432974376)) (node (lf 7969714099905612644488) (lf 1630359) (lf 3473729) (lf 131954818023496)) (node (lf 1958065) (lf 9445746397715736690848) (lf 1597475) (lf 1153049061109858372)) (node (lf 117111747289221) (lf 16175194319) (lf 113259361976336) (lf 117111747289221))))) (node (node (node (node (lf 1138821) (lf 5302198343) (lf 62129856946281) (lf 9664708624)) (node (lf 17043571204103) (lf 44535388905489) (lf 1720444884832075870) (lf 138549740404776)) (node (lf 3959660571) (lf 5973385289) (lf 3375433) (lf 123158993305676)) (node (lf 35737416572945) (lf 1925349) (lf 10200834072) (lf 35737416572945))) (node (node (lf 11074183301) (lf 7969930299079227113608) (lf 8892402629997261095088) (lf 109955994861596)) (node (lf 10035389090457605750796) (lf 123709085573265) (lf 3293453) (lf 16912842876)) (node (lf 10805772432) (lf 1007643) (lf 3424597) (lf 138554572243056)) (node (lf 16308936883) (lf 15638257863) (lf 1597612) (lf 16308936883))) (node (node (lf 92919001391241) (lf 100344827939109294114947140) (lf 139104664576181) (lf 13825064988)) (node (lf 29139004497941) (lf 1990867) (lf 3408159) (lf 131948912050234)) (node (lf 10847144904496058220550) (lf 6241820701) (lf 3178861) (lf 1062946279820984368)) (node (lf 35737953542169) (lf 1080992018976014504) (lf 15033720928) (lf 35737953542169))) (node (node (lf 42333143932939) (lf 8191291231262545068174) (lf 8389615723) (lf 14227767326)) (node (lf 1253527) (lf 680007) (lf 3178809) (lf 13690830912)) (node (lf 11611234443) (lf 1843297) (lf 3416479) (lf 17181474884)) (node (lf 565315) (lf 139104127590605) (lf 9663905808) (lf 565315)))) (node (node (node (lf 1335435) (lf 15503843527) (lf 62129856913457) (lf 11543969816)) (node (lf 9731956875) (lf 62128917192777) (lf 17249042672) (lf 112161729380410)) (node (lf 10403070090) (lf 5973286937) (lf 3342667) (lf 116562057658446)) (node (lf 1369155862660448272) (lf 1925315) (lf 286748) (lf 1369155862660448272))) (node (node (lf 2617368583) (lf 1663051) (lf 7986896947) (lf 92367432777756)) (node (lf 97316511015053) (lf 114912724066449) (lf 3457297) (lf 109963242962996)) (node (lf 319523) (lf 1810587) (lf 3490139) (lf 13959323728)) (node (lf 64324987412501) (lf 62129454243913) (lf 475171) (lf 64324987412501))) (node (node (lf 7379382255801213173892) (lf 8117504253868195217548) (lf 134705544077493) (lf 16912449564)) (node (lf 83418980840614172431630340) (lf 102762974726248130400632900) (lf 3522847) (lf 13825065018)) (node (lf 31339370061863) (lf 15101305045) (lf 3375473) (lf 16375873652)) (node (lf 12416622745) (lf 7449960491) (lf 16912449571) (lf 12416622745))) (node (node (lf 95117487743115) (lf 1712209) (lf 138555311407338) (lf 1032222)) (node (lf 10330428896601853558792) (lf 974919) (lf 3391803) (lf 15033172032)) (node (lf 792728653582860428) (lf 1585320401457348688) (lf 3539325) (lf 17181573200)) (node (lf 1663171) (lf 69826572574827) (lf 94567664140304) (lf 1663171)))) (node (node (node (lf 1409359877) (lf 99135754527527676485877828) (lf 13577312605488510795824) (lf 112160387203096)) (node (lf 13892706439) (lf 114912858317001) (lf 3195139) (lf 13423181896)) (node (lf 1279072873654468628) (lf 15101272265) (lf 3490125) (lf 13825458254)) (node (lf 11879653521) (lf 7852564549) (lf 286750) (lf 11879653521))) (node (node (lf 40133852274697) (lf 99740291179273090748661770) (lf 68727329415253) (lf 475164)) (node (lf 7674638256168252850316) (lf 132506252353737) (lf 3424537) (lf 123157382692916)) (node (lf 1400995) (lf 9224371956932425629850) (lf 3408225) (lf 96766418878476)) (node (lf 1098979476296319140) (lf 128108608430249) (lf 1597504) (lf 1098979476296319140))) (node (node (lf 5033271307) (lf 8707854109071898083468) (lf 1135041811574325428) (lf 1409054)) (node (lf 99516071190661) (lf 9003002018649834406084) (lf 3162411) (lf 16912449594)) (node (lf 128104447385737) (lf 16980353237) (lf 3178869) (lf 1071986464424575084)) (node (lf 1414197357163397146) (lf 68727060930667) (lf 1032227) (lf 1414197357163397146))) (node (node (lf 112711552868493) (lf 44535523155985) (lf 1711436586065690716) (lf 918826688061112360)) (node (lf 10330573028832560971784) (lf 2023641) (lf 3375425) (lf 112163608428616)) (node (lf 1062944631225090188) (lf 8302034753247350751392) (lf 3473791) (lf 130857722298476)) (node (lf 117111747322053) (lf 132507192090831) (lf 900799095143661584) (lf 117111747322053)))) (node (node (node (lf 13221568645) (lf 114912455614601) (lf 141303419347153) (lf 123155503644696)) (node (lf 44531361898509) (lf 123709085573321) (lf 3318163) (lf 13825835086)) (node (lf 1288081172555055126) (lf 1007709) (lf 3457359) (lf 14228111444)) (node (lf 132503030833321) (lf 16443547845) (lf 13087604776) (lf 132503030833321))) (node (node (lf 92919001325703) (lf 15772278987) (lf 68727329169461) (lf 116553870213148)) (node (lf 12013707411) (lf 8855446076609906933904) (lf 3473693) (lf 109955995140154)) (node (lf 99517145063557) (lf 8389402717) (lf 3539297) (lf 114358739402766)) (node (lf 2023591) (lf 1080992019110461640) (lf 14227767331) (lf 2023591))) (node (node (lf 11476770955) (lf 100949364644900102929465358) (lf 2023667) (lf 524318)) (node (lf 810731505810817156) (lf 9003002017000365523092) (lf 3211569) (lf 1135017065582231616)) (node (lf 8560118009301034123400) (lf 1040479) (lf 3187075) (lf 114361021104176)) (node (lf 21475369008) (lf 139104127639725) (lf 138551552360572) (lf 21475369008))) (node (node (lf 918828891648401546) (lf 62128917192783) (lf 1153060609606910172) (lf 112161460944936)) (node (lf 7969822190145161576596) (lf 2023575) (lf 3506497) (lf 138551887888456)) (node (lf 1400975) (lf 876647) (lf 9663963152) (lf 1400975)) (node (lf 8412670172896167502018) (lf 16040943823) (lf 116557896908816) (lf 8412670172896167502018))))))
set_option maxRecDepth 524288 in
private def p14662 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x99a423c09500292116105830090870474192825c908308e4129483f88f609420fdc2c3089207ea41ec36504120c0241dc4ef098d1ef621f87bc90730d8c1a882ab06ed20de0738798904f0d343f147e5887e1f9228bc53d0a2d1ef6160834d0f791fee1b187fa9047041408b481d88ca0d3423a47bd88ea03343de47c586b61f123f2c34d0a650db61ad836c8f6f073c06d88088abb0d84070811e8a170d1c06487e2898709e441140a7814e1a5433886930d521a940c481df09ee15cc3db86568977030c07f42d18aba142a077c2c101921f8c3c982d0814f1a5433880ef014d126e3cd81da81df0c0c0778317093512d629f87e305b7140c26140ef89760b6c34986a30622209c30786970d4200ec1a380c901de12d43f144bb86060c6424dc49b0d4510be1a9881c814f19c434a80a705b620dc16d86a306a620aa16dc8270c1e1f9435440a78d2a029c338842f091a0b6a217c2db06a6201a16dc6a30d261aa4235842f05c60c143e186a1038a0b6c34540a78ce21a5425d80a7106f123435140a78ce21a5434981070d460d8c1a98375057a0a94158865706c2029a2b8c36306a612341bc453b8ae60d7c2b8848489771a5c185849b8d261aa4217c10706820d6c235836d0a6a14dc29d85730ace14f42768571097613fc0ea81d7090a121c3f18119104204cc05e842f079e126a271c55b09c520d61a0846b1067041c3e9c7d310630b94171840c843b07cc10e482f862a0b6a03ac075002920b616082d090570d8c1bc837510530af409348278392183a3cdc7ad09f1153e2a78418814f17c434f869d030e0224090879b014d20961a388149047081c10d43c7824a0f1a3dac0cd022d14ce06687b4893b0014299849c8feb0d0408283610fe90b6e22682da904307140ee40f381c203ca40fc5370ace12ec08c45198186018c08a40f78ae61462077c0f705ca03ba40ec48d100d206e193831f022d06be0d781168fd703cc25b84fa8aa30b0c3f540a780d609dc05340af858602ba16bc5530aa107ee0fd82d685b70b0c1ab82da903314ec29e84ff03c5205e150822c902b032408b47ab86c21eaa3d4c0e103ba1ea43df48138f8213e2408c34d018e1fe425a80f2881b0d7c20647c386be1f0a407c0dd01aa0052406c1070ff112061ab84808f9b0d6c19f84650f99202e260853d0ad91036206811e9013039c18a80fe8f6f11ac3db41e18f5207823d3c7a703bd1e5e02487968087010c01e801489df159c27742cf858207cc167480786c60adc18b83748a03140c28048058aee147e2a9851e90070c9408c47cd890a1f341b642db81b60b6a400c1b101e11ede08687b68fff0aa413547fd85de086a3fdc35105620dd23fcc0c7022d1fde01b80f087570414232811707561eda3edc0930f191f161a087c4898b13dc27f85730a7a131429d87db023d1e8616187a08feb1f14070853f023e133e28184ce8fe70d441598376896f157425b47f183ba11ac08684f70ae61eda3f7c4f709fe15cc29e84c50a76047c190836c8f571eac08f47a78f4e15c23f2c35f06821f923eac7d509891fb616182da8fd707dc16b47e985860b5a3f3c53d0a751f9618687cf06d91f8e0838116896b1eb425a47a3820a03843d1811e8f031e0407947e181c21efa3efc4c50ae61f7627b81de8fb70b941b647d981921ed616087b48faf11a423a47d386be1f4a3eac5730a691ede1af87b68fa70db429a85730f6f13142b887b68acb0d7c2b247b9869a1ee23e8c77f0f9f077429d853d09fd1f3629a87cb8ae615c204dc09b02291f261ac83e108fd1f1e29a877e8f8b0c341b647c3890a15c42b984f703b9159619f87a50f76159417185670a6e0db23e0c5670ac91efe1b0810d023d1ef62b482d30a4f157429347bb86be11943d284850aca159c2ba45258a4a159c25a47b986be11943d285650ace131c2ba87b7823e0bcc24247b585a61ece293855d097a045a290c5210ac91ec607380fe8f5f10d423a44cd8a7a13323d6c56709751eae0ee87a9898a1e9e2b984f68f4b119423a47a3822e1e7626283ab8ae612e21d4c3630f3902be1aa81f705b1020e1d583a9060101fe057807a800f01fc003808280b30f3c02c81648f430d3c16d4559874a0e4a106c20d002913861898300892b12540024497892e0012241c55f09c111f6271855b09b50cb623e832d0905152e2a58558893701540b284db0936138c0d144d38abe134a26cc54707b5135e2b084d8896313842af84e6894b095c252402b83d600ac1d08202893f07ac01583a1040905160978144819f033c24f84b084af157c26b425184ae0cac128479f847a094a253c533094d150e24d854307051e761a7831106ed1e6e25684518ae61312218c431073211421e3c363062e0ae41bb43c5878e0e141e2478986c60b0c188830084cf0d8c14c823904cd08b61b28788845308b417a82288f330c6c08047978636040a3cac5670a491e4e293855d09791e461a0811506d61e3e25d85218ace14da251c4a30a410bb617982ed09091e361b2820904720a5c133478b86c60a7c3c4c20904d51e1e1048363053e099a3c2c36305560d441ba4783847209323c0c4c50ae612ca3b8c361021a11ac090840d890a0fa6266853d0af10f9e08381d487bb0f741f3839287bf0f7c1f483928813103420487708eff0d6c182833b06d9) (q (ReplayFast.packedGroup 6 0x204c0ef47798462022408e883f04b91d363bc874c8f13118410787888ec31d841b9875e8ef31de41b9876a80e7073409d815880df01bc039801481ff0bdc07f434385820d0c28644a3894610623abc0e70ead22761fe826490b3043442c410381ce011c0e88102845b0ff4116489b862e0a7c1bb489985ea0dda26fc34309bd225e1a4887a8f9312343e447b9820a1ee2446c3511119008e02f80228a7b0c4429e41fb862607ea436c0cd10d91f4e23287d2912b075427884ef099a15d444847e58fbe0482270c2c309c1091e11882468f7b1f9419387bc91270c441a787e8878307ac0f6838d07160c5c15c8225044e012c1e0445383d60e441c5831505b21fa406d845290d30c1c2e142bb857621a2448c10d111f1214441c2f3023d14c615a81eb03de14c2434c1eb03da012418d822690c707ac0f7835907c209523b2c2710ec9207e19d881f0c61157e2af878f101906de09d81b68a7b0d3c16c4479861214f2239c473063e11e23eac36f0faa04821fdc4cf0af6121a1fcc3fb07f20e4a419c149038111f60538632879b11f40d140d1879a0592060c0d10181059e0a4815880c3059c03047cf867621923aac34d08d220ca017c02f0ea91d5e0e781028eab0e8c0974749839a218a318c30510d1135e18c8378886701540c7c3cf031e135c0b2422386320494219420584460e6c00f820486d70c2c13c836a8bdf0c2c441420386821f3c1b6416b803e0e6c111820281031d5c3a484150ea9008e0b580230101112e2f7863100d61a3a0a0c141089606da055c06b0155223614c8374911706ac2f94533820e14ca2aac7ad0aa9046e1a7831106f1044e0898321023508ae1de822a91130cf41b54887867a0a241b5488580be01f2441c33f06d5210e263806b0696210a057c313015d0086010802505b102460478091002920ee41d81d48037006c03e48039006092a1f1c3e308fd22061f984888ab70a1411882070ab521fe082855c90f70f6443d487d80d60d2c08c487b88d211da3c0c52b0ad900de103803681e303843c0855c806f00dc0784879863e0db21d3c3a7074a0c0226fc1f31059135e26b84de90ef041c1a6811884570824150822a90eb0a541b748238682208a3ffc10702311f26217835305620f843ff87c88e7707cc39d4873898213c2298c35907c20932145c28b00d614c2436c34710da1dfa294c2b5016914963e084c681370384082830901920d1c29282d30a4614a422882db013604722a1c4f5097108de2a1823690e311943de486f8f1e1f12436c5370f5a208a435c32b06e90a6e14d8268866f07bc19b40a9807202a2434c33b06d5219e21f87d68ecb07cc3b24865821a11ac3e948638292056a1ddc3b707760e4a430c0890239217e1ce820290bb041408f485b84260c023f9c0890fe5216623484f4909712e422880f71096047242bc7e706d909961048264906f01340e888368a8f08c427a42ff892a151a07fc2ff01fd2156044812090a7081c2b04851840a0e74129484f810a1e8e14d82390f451e0e14d878289b30e0c26c484d879613d2250c2f505fa0402002c4a1000910c60da84310375212e178825c90871eb408a451d81121dc2078c0e1011203c425b851c8a4b1494169421985a2086225fc24b0a2612fa41fc51f09951ffe19a82530ff30934012820485930f7411d824c834f117c0d382c88a930c8c2454545864e12121fbc3110a9108fe1c9823f07ee0992027c01d009d030607480c08a3b132428e85448fe7081c12e451181d614423f7c09304d11f662a881f7107d1e8e1fe82688aab14dc1b544a3894615522b4c46509090b7e2b48474834b113416f40c1834a030222bc39f0405115611c82648713115c1c484548f230c9412e452d893a14b22b9c39b0405159e1a687d68a4b149407845618462096a2afc3410fe500a601482028ab70fcc12d4553873607fa2a6c01d003e0b622a4c34f06e914460748014848f091c12d80f70a2115161ae88428a670d1c29943ab869a0eaa1adc35b0fdd15061b087a28a7b0d1c3ec44c586b61312298c35b0f21140e1a687f886e30d943ff412186c204820fac35b06e1068e09981a282cb04c40b2413983ce07d2096c12d027109761ae825c85a70b0416942d585820b521b7c35b06dd12161af8484823b0d8408e412386c2048a243c35f090d122e1af848a84c70d74131426186ba098212dc35d04b5097e1ae825e89e7140c279452b8a7a14aa260c53d098112662ad8498892f158424b45158ac21522289c5530a2912be2a984ae8a1b159c286450f8ace144a27ac5730a1d13b62b984ec894313d4250452f89ea15321c1c55f070512562af8494870715041c1452d8a8a0e0a194c531065114ae29783288a1f14ac194450d8a5a0ca211bc50d046d12862878236800b12840024499893200120a3c46b021a1032097c12f028d047e1b0811e8fe70c341b5c35b06d5154618983550aa112261af848883f70d5c0fd443386c61fca02cc13100b107fe0f581fe840b07ac10242c9858e10ca060c2c901810dee1b1837a86f30d8c1bc437786c60dda1bac36306e90b7e16182de85b30b0c16c42dd85860b72100c1eb0401080e0f5820286fb0d8c1be421383da084a0b4c13702d109a61b2826884cb0d94132426b86ca09aa136c36504d920e618b88388f0b0c5c3c248498126) (ReplayFast.packedGroup 6 0x47a414c4ed07cd0b16023812a821f0044009810f05892046092837c80ff0a9403f469b869604ba34cc10501c22042078c10501e1115e08d882907ed053634d82a50d3101fe1a5812f0d3d017602e807e81070534041401f8fda0b644588837003e115a206c2eb05d2103212fc4cf0af6132c28f808907e6097a448c575098e11ac44842c981860b2207bc0f709bd22de1a388ee8fbb220c3ee481b88d6121a236c1050fbe077c17984f709f21f2c3d6881b0909069e23681a6905b032441640f78a4603dc4294857869a041c27a88d0908b0384082840c85a70d1c16942df8a4e0c9c16f454386be0d1c16081070a1611ac2a147d3820a1f4a418c4b90f5a1f2c29b848505c60db21c0c0e30961089e0828119097211443e5820990ba0bcc2b4412f820a01ac13b8844815b011c080400384721e34104824f015a089a000c0030002068c1c0812e90070d540fb824c896306b42584777818608323b9c6590cda10fc333421f8de61bb421f86ac8063087c01882128edb041423287c308270bcc3d54103863204940814409882610243b484070ed5104e3b6877308261dda3dac3470f6912c60e584b109ad145e1a6806b11d215b426085171005158607b87cb0ac21f26177848a8aaf0d4445b454588d6231a279c34d0a9111fe23483e68887236c0ef43b785c6215a1cfc1c70aae110a1adc299076d0cb60e284be817713dc1ad84c50f960b8c2a2408b9062220c29a406785620f84246835308fe0cb43e48335073d0166118834b020a0d8427a83290a1a12e426784f30a3604643f1826d0f7e075c429801900ce02ec0458059093a137247ec4890fb908661858207043115362a688dc91f70d3c2a688ac911309cc44482610a690df618c837c84a30f9412844d7885a068a18bc2b9062e0dd20f6c12509ad010618d81ed002a010411347d5820a1f523d7c7af04191f9e2b687e70c61228e18a80d9114515561a4806b0aaa21da0a7c2e505e2086a0a2c14f028914ee23281050fbe077c179853a91f3119424383e90ab923de1a288ee90b70d343d687c1104e216c3eb48d18972158c413856710b7030c46840838106216a2a4c0c70a8109861ae833d0a8d097e130825f05de152247ac7c50a7e140429b87ad0a6a1f2c2768341061a11ac083848703ae080c0ef8119039210ca131c3fd0539048e091812105e20bcc192832704c620142454819831a206443a47bb85c61eea479c1c703b923c61a0836c91df03242a0426d821a048204bc09704d920c6086846b106207d2112c7cb08a20892476c187015122fe19f836e911f071c3d444df860e137a3e9c33f0fa5220e08687cb08a211ac447487987e612223c8c8bf0a7d0bb61408790844b0484091832705d9082e10582248a7714ec27b448988a21f2c2438489064e220a1adc4f709fe0d6c3e587e710f20bb2475c1ef03d60952474c46508ed200640080f491cf155c220426d847209b2472c33f06761c721cfc39f04991e4607b84510112048c09082f10f210cde0708122858b0b1419b48cf87ca094a14ac29503e9229607381d110650eee1f082ad04990a76049829d076f08e4134429b84720a6a0fec1fd05b10dae11c889c812b025445242978072086a132c239052e09920fcc1f90499086613c821906d506c60d8811685a7032416942c980c6044a157c27b04b508a61f58077119d012e1ac82af009615440fb844504520edc16483ba91c7065c0b348e18f86236646c81dc828305041df416f82fe02b40b748df83420702297c28f03e9135629784d491bb0b6422b87ec91b7215c27f48c186b201dc1f588c091b313e43d6881a91af13140ee48d586a6123415e837a91a7113410648d1886a0832248c4910ea112062268480833b2024061882280e706740258072919f04ec0ce817882d706740b588929017202c23b48cd83be232e3cd811890a3214412745578706155a464c03d00de02da463c10d1129033e05e80ce918b0f2c1ed48c38a5613c2460c239053a094a45fc50103bd22f60c681de8f630d44158837689cb073c3d840cf819e139242ac10d10a90086010807c8fbf1f7c08f485384e2214a45dc1c30186202244fc469113e11d244cc3510532226422a48b9831a02243f248b785320dda45ac31906ed086610c853891670cfc1b6484b90160462422c0890462212c08c44bf8312078a1cec06b097e21f2115c04d04550d962308844858f0d9410482c708be0c020ffc39d03fd22c607381d1020122be24682a507ed07860f0812085cf0224118834906c20434234812105ce131c175850c8fe7058c0eb47a1850e08c43f9420d86221e820f6c1ed04190f8e24683e28ef30fb41324749829207340ac444983221d2220dc19100e50b9e1b082e682d71d240b5807285cf08c404482770ef2047417383bd8a1a131a1c6c19f07790e2e15383a88467106c0c14073829201ca100c4490fd90766119818e82c30e2c1c683be826708040ff802b003e0e6c0b04131826204cc0ec41bb827606ea456c3110f42115c29e4573826a04dc0b74221844215ca42cc36110b122ae139888891530f540ba48a7886a06840dc426d842209b2154c2a907fa1fba270c36504121382452c0970029148629087d6845b0a8411643bd877a1d2609d8748913b0a8444e48a38a9a03f2450c0e1028d21ee1a4887b113f))) (q (ReplayFast.packedGroup 6 0x232c0ed4359896a1dfa1aac189030e180a100c35704010cee08688d68053224c014820c864f03343da879309bd0c961ac825286470d4c44d4317889e1fb217fc2a70fdd0b86083834d1096159a067c65b10da1b4205ec39b07321fa200cc0bd0032033c26b42dd904e21cc23f42d989f2077a169c4ed09ed0b3e14c82390ff22102166c3b10e950afe2058234857711ac0ee87c3076e13fa140c469020e230c0eb4273839e0402130c37f02c900be1d1802f09aa0fd212fc307059d094608287e48497117c2ac4249868e152211ac34d11d100de187803684330c2441641fd862223ea0b7c30905a502c6058816e83df0d641dd41eb861614ba0aec35307c503ee0ad80fb02b907961a581e5064a0c8c405887c83cb0d2c035824b073a144c193856b08ed06ce1aa81fc810302040d9840b081e1d4a0d9c747080e1d1208ac3410fa9034644b80d080d30d1c03480cb0229069609d81d302b106460e980ac806f09f401b416986a60dec1bc8319024d05860e184ba82231fa40d982d8821f214c28d850f069608c41ae81f301ee0d0c088824881bf0414090403580921e62006c00d0b6500461a08814801b00d42db85bd001a170c00885cb0676165406f85cd04fe05841b740df820e00342e181eb01be1614140881f00c601ac2dd85a7055a094206fc2bb0b1621bc28540118b7a16dc01a80df0b1600440b485cc80230aec2178011021d05a62ca8107080a0f042c288b90b39037e01a85bd0b6e00342e181690b2900360f5800d0b9614f444980c3086a037c2ea8595025b0d3441382db0ade1f5a06fc219069e130c1e3842f0b0a17742e6807b831a11ac1f987a6801b0c4c0068595020e01ec2ea845308d216ec130827305c222fc2aa85370b0a1f0415d88970b9901ee0f5859506820d5c16c80c30fc612e43d687cb0a6e17741b6846b05c61212006c58b062607ac006801300f6030c096835701be1fa2096c30d0baa0cfc45984b50b2901ee18981eb05b20b742ca833906ae10d43e285210ba900d62de81eb006a01ec096819106ae17342e585b904fe0c2c0f2858b0a5e14dc3d685950682157c3f181a50b59079618581eb062a165416c8341018612d429741a5818606920c8c03500f616f42e585cd0b8609fc31881618a6a1f2c2d085dc825b01ec01a81610b7a079424981ef0b9a172c2be85b911ca17542e1827f0bde11a418b85370b5a1eb43e087d708ee10ec21b83d70b4e08d41d883af082a167c1c1813b09a204b40c88758846b07ac3be82cd104e16520f7c5cd0b7a07ac0f785cb0b72175413f85ef08d20cfc29b87c1112e11dc2dd83d50b4e0d54475824d00ee0afa10cc1eb001a004c29e889301bf113406f412f88d20d74118825e80f700d42e685b70b7a16e42ca85dd020e16842bb851f0ab616ec2ce85a10af213343f088b90b16088c2c240358b7a00d42dc807b0b29043e2dd85850baa0b9c2ce407b80f608640978391071e123423783630b760d44087412f80f6086424685a3057a0d741188271046a03b42ea812f0e5e215a11ac219091a0af40f5858b09861d942e14219857a0fdc408858b0b8605a645b859c825f0d2c434858b0b8607cc077407b802216ec2c2834b025e1672008c1eb001a07bc008807a806b16e42de85cb061600d42ca81070bba22ac29a87cb08d612141748888806b16ec2de85cb02d209e4185840506ba07942ca8107068207d429b87ad0f821f8c08c801900c6218c2c280650afa17542d3846908ea11dc1f2839511d60d542e182c1059a03142868219046a00d417f83da82d309e418581eb071e004404c85bb0a620ad425281690b1a1d740fa85370f5a1f0406886a6894b0ad403b825088a70d54229424f855a0f94401407b86a20ac4126824f07ca01ea068c469069a21dc41384770032015403684a501a1168e23584690bbd098613982610a6a22fa2d0c46b07e6121a2a7c1c711cd12fe0e484be89870d3c229447d820a210c42e446d8616130a225c607088f19bc386869b0e2d10361a8837486f30d4c1ba4317867e1f9c433414d897221f206ac8b305c615a203fc3ed010a0d6a02cc3f30a9d001e35486a7029a1a5422381c90ce20524319807f0d26001c24686a50cae041c23585a30b4e03843f088b70fbe224426786a1030a0634277857b11a617c40eb848701ba03540b183ed0122060a003c14d0d2618cc00383530cae016445b83110d4101661ba8379020e11ac2d285a10cae049c206831705660a9c34b869d00b21a7a223c695029a195c3d48692829b001c30740a7891a1fea03fc1c70d15001e32b8633020a029c34a847d06320d4c003868b00fe1a94091818d0d3e23f43f2846d07da021406180cd0f160d6c458854d0d4101fe1a9848d0ff60dd403f869c800f18cc05381d10cae041434a847d105e1a4c2358883112a13dc0d081df114a063422c86a5020a029c04c831906a610bc24687fb03320dd4099800711061dc425c808910fa0532003c0070d1a1a3c225873b0d21069e22381a688fb17c4081847c91cf0b4c416839711cd236e23587a68f8f0af41d4478189121f1a0cec7ad03390a0e1b682e50f7d048e14181228ac309d41ec846511d20fcc2b0856284bf1e0444b412387e6097c04481228a2f0f6414685168f4f1e9c24347f7861e1fda41bc2a710211e7608288230f3a) (q (ReplayFast.packedGroup 6 0xd4415880e706320d8c224841b071a0ee41da8205007e0b3c109824d066208ec1258300800b19bc0828347019e181c36c86a9116e00440c688b9000a099438b872b00c601ac1a9870d07d60bda084c3fd04a9033e008866f116e189418c8105068e088c092870d0eae139402480c307461c02036c35d0a8d0156117824c80230424067810900da004402a86aa821301b436980110d6e023623580cd068e1f8c25c84ed07ce1eb427c87cb090a077417181ad0a6501b600883470e4a1af411b86d880a7195c3fa860e8023014c0d4801100da01543bf85370f5a14d4182834701fe196c08a85f480a702640d4801100da01543bf853905a214dc3d6853508a20c141a3810901fe196c2d885af0c26045c08c84430fa21e04112885d01ce073c06180cb018a014c07280350932125436584ab09ce02340e5825902a2054c0a740558efe14dc3d685350f9613b41a3810708d61ffc0eb81d50fc612142438055079e0594062845b079904b632d87d30dad03fe08281070cb501b6008834700da1804369810708d619a409582dd11061f74463861f0972061c0d081cf022e1a0c06180ff114901b6008835f03520d1c16080990cd2041445b861f01ce073c369846b11062244463850d0972148c27781170ffe075c06180cb018a015c1e880350df6059426d84dd09c6129c26b825f00d904561128119013a110a008c7250db2045436c87250132041c18285db0bae06a41a3877f0a6a14dc29c84510f5a0b440088119022e189406180cb018a039c0e780350e0219bc13687bf0676014c0728443093a125c27584a90396054409641158c0e0454337422b863608aa0a1c10708ca0d7c1a382c10a0e142427a87ad0f8221dc12288e881af035c0a181b4825b054c0964283808e22c2085c10709de1fcc08540ab850e00e4055424389361f8a11bc0cd06b104c60988542846b041c235828283d30e7c3f1410f87e6043a098c479097212f43d684ed0f96149c27c81d704860752071c3790469019628b818d08ca0d7c1a382c1020e236c44f88cd03be0fbc1f883f3086e10ec03284f709da13d409881e9046d021e23284b905b60afa002c107031a0d1c160836101c6099406580c503be094445c806509ee13e404387c100090b3e1a882ce84ab0a6422a416f868e05ba0bbc35102ee095412982ab093d05be23c82df02dd0ede27687cb0a4e13e40eb81d50262090e1e8842d06120d1c24281dd08ba153a11ac45d048608d21d7c4650a1612e416d80d1057f1f2c2b782bf090d0e9e1a3843f0f7621c21d1c7b309bd0e7e3cd832c819f03341a382cb0efe12d4067439d8d9e1a6c366403186a20c643f187ff0186018c0808253053200c2141c28303bd0e6e04280de873306342f8430381920d1c2858117020a196a17cc18d06aa1a1217bc29910810b7645b8668821322dc1a386690cb604241b642d3868e1ed408b80c90c210b1e1a381130ffe0324309400586f213b40828347058211a443d8859026207a400240d188d2041c0ef84f709f213b43d687c101a2075a096c46d0119038e0828117025a0b7425c87ad08a213e43df81dd03be038c0c484b0850b0acc20641098f1e142a07ac2b1119d03c6376810900b2101430d85c10b7e199c38f80e110ba133c2bd82090e3a0d4c246842f10561be417b82f906061c7c33386d1071e068407881c3039220cc34040f18cce038442e84c9096e03c407a80c700761ad434081cd1065051621383730849016638d8145058e199c376871f00b217fc0c68123050a1c3a02cc319024a040c34081890a761c741a983c706ee1be413782a707621c3c43c8058858f0b4c38c4285820a23f40ef87e507da13e404287ad06b60a12132c105119901fe47e807f0fc907e611c826507fe1004163839307ba07e20a2c1450e350a1643e8704828b186c08486ed028a1b4433387e108a213dc26482d101c211c43d4888f117a072435a85ff000e1a04114841b00e6112438280330e3e1be41d68147061e0a143fe41098c36042438c41458e3e1bb4368871d0e36199c1a6853b028a220c205856311d105662778158872b22140b843918f4220fc42a433786fe21da0a6c88302990a36143873283cb0f6414681e4828b11ac44184870972158c2ba857909de13343f08144837306e428c817485a706fc3244295910614d414a82e505c6051a141c2d303a909861a08874837f06fc3684115820e0d0426281df04ae0464052809d0229095e25c87ad08a214dc14141bf8e3e20d433341af8a6a14dc27687ad02b31f0400c41458032187209fc18d0f2221d2022c1d3027e01140ac410b8f5a1f0408c847700c622a2084c7f50ccd01d629b88f080e301c403a40f390fe00b61f482088033041c23f834d0ace209c43b81af0031005e070846511e610e421e81c709ee13e427d87c30f56114424487c1096e0b8c22e810902160cdc474880101e60f2401680170a590446232833f061a159445987cd0a6a14dc29f845b08ba1f2c3e08501090e23a40ee839507920e7a041c1bd037e020a015c02b022100062698257090605140008260871f11ac086883b0fc10e0e1d383c286ff220c25c4081880602021bdc26f064908d61ca84d8841315a422d845d05d211941af834d020a1ee41048227098e1f04286823507960e5412284d886f3119c426847683b7) (ReplayFast.packedGroup 6 0x19943ed866281eb0d0433786bd01ea0dbc0f5827f05121c0438b87db0e1903d629b853f0f5a1404411832d01860a0c344406581ce0c540768001105e036c3db812b01320644077834100ca04b4432803d0cd9019636c872b00ca1a22077c7250da619a434181890fb90396094849081c70d0407f87c50a6a14dc22887ad022e031c32c87e10d55037e30f86690da6223c35b40d5889a06ea068c66b097e1952067c3df0901032e1748484818b03ac0a581c081430dcc3b4409b869a04143dc876d010206c2043c12507150206043853a8053224c15382b9056600a442f8221070a0e1c040408d820a104c47040758682095c3f1406f81c2071c3d5406990461e743d682e500e901960c480d080c30ba42b4405590b6234427c84ed03ba11fc0e188de80930d0423588310fc500f62328341035e20c406a81590ae9007646c87c303ba0bcc17187ea802307c402a4005857a2042000c005002200740248105007a22dc0c68001011a0e9c36b86130daa10bc24683190d961fec19386cc800300740248001007a063400288b7020a00441a385a90b56184435586b9005a0c6444186bb0972123443e87fb0d6100b6113853b013a063401680de809300040028659011a196a01fc659038e182a000c049000200f60028105003a00441a387dd11fa1f9446683ed010a022403586cf06b61b32000c005003a00f4024801100c2001c01f8065013212340b482a502ba118c19982cb00ce10bc0c381cf020a0c6407681a906c61d8c1ce808303962244463875b09ce13bc00081d680cb063407381cf01321b5417c846b118e052420d84490342070402683a5028100fe0248011003a00140308007020a00f416586d70ba2175444187dd097206340c3887d0e4e1a1c01f870a80c300140248105007a03b40d4801d06be0d1c1608465044e1db43dc853b00d6027421d818d030e037c0e584c709d21f042868515118a23a2024c03d003a00141af8011068e0b2c160804901fe19b432d800708d6073c03088cd03be018c03584f70cc613b427a83eb03ae08bc0b1817680c30b2c0c2818d030e19ac32a842f091a019c33081330ece07cc3314049807a0074002835f00220d1c16084650cae03fc32d80650cd6012432a818703be233427b806300d613d4331822f00ad0126032866b0b32167400882cb0892106c01f838d075a00cc331866102860a1c183821c807b06a400e800506be00441a382c1007a0414024861308d6220c3ee889109720634286860f058e21f4310822f00c6185c02bc35101e901260028105003a0d1c064809b01c221fc47b847d098e13243d68795096e01a410c87f7072e04e4282854b088210ac22d8844807b182c01e8471061200141a3865b020e11ac28580ef0a8611e425c84bd0f5a079c1db403d8c1606a401e8309000a0d1c36b85cf0ba6041c235850b08f212e425e84ed0f96149c0eb81d5090a121c1e7842d08ba239a01ec309003a00141af8347058205bc21b85970b3603fc32d830301de150c03284b905b61f2c2b7856901c623a200ec005003a00f42f9808d0be900f600e803d00920414008812504460c64002834700ae0d4c2b883c706ee09bc1538061011a1ed436a86cf10f212e202bc005009204140088125068e1d4402b848f0d561aec0cd846b1122042c34540618d621ae435786b3060e07cc43c83f3040e091c28388fd082a085a02bc00500220e9c3da87ad020613e441086868093004409282230632001402b83530ae20f1c1bb82a70091015e008812505960e243b9874e80931964331866b0cc21994066804387e603da01ec01d000a012408282d3116e12e44418612803b028400e803d0b0615fc002810503520d7c1a382c100ae17d201ec011024a088c0028319020a0d1c0e780e709ca1e5c0618117097212f444185270d9a137c365401d814217a40088125003a00f446a866c807b0074008812504460c64002865b0cc619ac336846b06a60f1c1bb866104de0a9c0878664803b00440928319000a0d1c06282bd06ee0cac197859d0b32195c3ab80c109ca00f400e804300de024403040c588e2088c331866b091e158441b86648143012400288b70b12161c08281a906be0d1c160861300af11ac4418891118e12e4277850d022e04640eb8057019603141e8816509b6138c24c81a301ca116c0a340498092182c20280050cb603fc181846b0a8612e43d684ed0f9613e40eb848703be077402d81c9031d0126002804908e2182c2cb859b0cb603fc181846b02610126002860b0cb619ac1d7866c800b19bc0828011116e189418c80050d7a1ed425c84510092181c0678729022a1c3434d83270e2e1c041fe842f0142205a08ac1050f6a0b6c2b784bd0a4e12e422880cd068e0d443fd848d0e561ef421f82e508e60b5443083d503e21e0c38b40cf8cde01243038105000a1af43da87ad09f222f2024c66f020a001435e87b50f5a13e425c8451116e18940088223024a040c3868689064e0cb40e287010e52078c15c8049085e061405c80a18e5602143de82e50239001633788b70c4a04141a380cf0c0e1aa40028729022a1c34035887d04ca12e425e818708a20b44344812110ba11241c680a301420eb40a78700822b19bc00885d90bba0d1c16582b106a20f9401f8689030e099412880630112210438b403f87ca)))) (q (q (ReplayFast.packedGroup 6 0x3fc33185e90cb619bc1a5806b08d61ffc46684b9030e13b43e5865503aa12140e881a108b220ca020c405003200f409383a9054a010402586050e161a6c38a404b8032026c223801f008f216c448404181fe0064331865b0cda19bc332823100c100be1f984a30ab500a601780e700320d3c09288a306220f1c46e80c3020601041e287b703da012c0238081011a00a40c9800680530ea4137802908f61d343a584150e85023634382cd0dfd020635c8685038a023439440478cc6196c33586590caa0d2c0f4402f8096010400c80ff008e00bc30b86230c42184c1a5862511061f742a284f7097206240ee8117000e18340e180c303560354308402f808e012c00c802f063e0d2c38586cd0f52223c38688c70386072435881a10cfe11340db8006805f01040258035008e0064017872b0db2223c2a086bd00e7030c469402f81c20d8407f80190a8221fc03780c3098e133c2bd807311a61aac0a3846b0b420ba4243802f0a1a0fb411782fe80e70d3c18886d7091e16841ba82a70e2900d601a8726808f03fc02580190cc619b4305865b069601cc3d68047000d01ce08b880d0186234c32c40478c16012c3368041003213e402380d1089a05aa025c471008200641a7804b091e07b2025c041009601cc3128097003101ce07f834d008200641a783110cc6182c32d866b112e216c2b684f90982195c0688503022e196406180730a9a106a025c0ff069a11c404c8019069e0c44025848f06ea0a9c05d87b9010210d43bb81168177198c2b086648083026400c8405057a0ea41fb8125091a02ec385866d0c461cac1a5887f099e15ec26384ef0f5a038408286d70f561f7c08c81c9008102ee00c82bd07520494202809901370064025866f0c4a025e02986d8809703fc00c846500ea216c468806109f215d444884ed03be077424386630c16012c0e481d880eb196c30985af0b6203ca030c46506be0d3442d88d10aea018427a406990b60b62029c85b098e1f82028c45111a1012e07f81d70cb500762328019008e1f043d780c30a8200fc00e4047898e13e443f803f03b9010623581d70866121a016c34d005900d600c803d0e1219ac310834b0a82030c4698034807b123422b40358c42031c35c402f8c32031c359401f873a196a00cc0350da6000438c805300820d5c0838315003202642e585c70096039c01782010fda11141fc801f015e06cc334812b101203f40e181d10d0601440c3809703c20224388401f805e014c0738001006a1c640208357062a00640238187003e1a0a017c03500021c6402980410da6172c2e380190096030c06c80d3005e1c1c01e86fb0cd2012438883fd0f46025c423405d832a0172024c855011209f410384c709961eb428f87e3063a0972017c05301ce00d4369872508d6041c00c887d097213b43e581d5034200bc0c3868303a205240e08459090900be01a86d30e4a11ac083801910fa12e427681d50342075c3e584510696014c07380010e32010441786b70132012c20282430386071434181990292070422c86690256122c13688550e820f3c0174047806a1b4c000871900a6010441786b706ae041c18a80190e0e01ac1a581db038607140808683009a1532020c03500321c8c2e285c90e4a0d340168668806b000401a81be807b0f841568041100500d6029803502560d0401e865b0db202ec03488bb03b900f60298315006a04ac073803d06820aec0b08048807b03fc01a812b0682014c025866f0c0e00f4061880903860744344818703c2076c042808900d61c5c3d1870c807b0d043f1879d09720b9422882ed051609b438b884f0e1900d61a0805301be00d401e80e7062a20bc02388650d7a0d04432833b00ea070c0e280c30135011e1a086590cde012415d80c30386071408080470ca900f606f8053006a20bc18a80e70682196c35586d9017607740778068806b014c073834101da0004071803d10ca0cec03a872b035e22cc0e180c3061600d4380403d800219b401e866e81c704b436c40df800206fa056c2b50f3d006630086d30096014c00087190cd2066c08380ed0e4a15144418891034213dc25c856309de077400c8723105e1adc0e281ab0d06045c08988a5008e0d2c03184590e0e14a40428770813702b43444041847a02bc0fb82ad01a60102029c0530c3e182c312834110ca184a029c05301c6037c029c00101e2012c202809b01ca0d0418687f50b36165c32d88f5009204441018443030e030c33681c300a6035432a40e5800203c40258405013619a42e485c50da61f84267857b04121c8c226838f03421ea40e181c90d0606dc351409b8e4a1fd4337404b80020164072831500961c8439483410cd61f4c05d8727105e1ae403481dd0186070c0e280e7101204041628684809703940008059009604ac04d8341021604fc2fa88650bd1026e39286d30cd21804032c18d0fb9012e000805901ca0194073831500960d0407a809b0176219403481dd0d5603be06181c3038a0404023867481370d0432d865901ee012415d846b0a6a06ac414404b800201640728065062a172c2e387250d6e1b4c33480ef0136220c2a281d10292065c0238723097206840af88b106ae229405e80c3074a1f8c1df834b00961c1a085c3410cde181c13088190a6e070c0ce40f786de07ac13f82890cc2) (q (ReplayFast.packedGroup 6 0xd2c09186e70aae1baa00ec0010de5006600084f30d59001e036806900e611c4003807106a60004031831900321ab400e86ed019a01fc2b883770de217e41118042803b0d4c000807b0bf21b24373812511aa0f1c04386f10dba1bac2ad88050b41006618c800100321ab40828001003a01643da837f0d91007604c8001091a1fec0298075012e12e434d88830d810066082800100321b9c0a686c88033014420280e706320d4c00083eb0d92220c09184b90dd600743c48557053200c436e82930ed60064204841502fa1d82028c0990002014404d8053012e1a6c373409b820a0004363814d0dc9025e08280010d86053437140518132000402886f080871b9c1e382a70dba010c375407f800204942fc407380d201fc039408d80d60cda041c18b015501d6082807480ff000403886f30002020410f881d0ac615b4260810500021ed444186c480f7000403bc2230bf101d643e87b50e0901ce00086ac80e3000437a4035854200d4270406d80021bba034c0010cbd018e000861480c3067c0d2405f827603ea02ac34706961c12029c48d054a05a2028c48d056205a2026c04d0835012e46480b8807f00fc3d84049868e0862001c2a3000500861a7831102f205c402f8020807f06541f28144806b0bec22f823e805b039c139401981421dd2006c1250f8d000600c8001001a199a00cc00d000200d42ff801900b21c7c07883190b8216fc016871d06a6029c246870506ea0a9434d870e806b0004006801900b21c7c20280f10b8216fc1118125057a066c382866711aa0d2c38e8209044e15e403184cd073602da018c0bd077d007e06e81b2803b1e1415580af05921f62006c01f00320c4407f800d014e007401886d50cb617d436c818d024601fc3674031803a006400f8311001a029c07f834f007e039c41780350092012c30385dd0bb2063445c81df0fca1c5c27b84f909fa021411c829903f21e2427687ad05ae099c1ad870105f60fb41498419082e0ec41ea868903a2229401881a1063e0f9a025c019009203fc23588911106231c3ee87ad09de13dc0d08185031a0d541cc81d703ba16042c285f30bda0fac0b181ab02922294089811705f61164230845f00c60c743b88147090a05cc04282f10aee04f413381830a3e0e4c2fe83ed07a60dec12d40498c061ca435c846b1122220c46387dd0f5a13dc0d082f903ba22940d58459022602743b84035803e003400c801d007e039c18880a7069e16742cc85e90cde19ac01a818d053207e446d81df046a19841f684fd03420a4c1ad8255095e021417d88ed114a195201fc0190622029c07f81271072155c01a803f0092014c30340498fba06342f085fd00831f841f485a0807f180c39487130c421bf43ee87a9111e012417c86a503861ae406180d4806b17a4337866b00f6199200ec019003e0c4400680a704460acc142801d0daa196c30986d901c2217426584cf0a3e15ec34983eb118201dc36787d9064a0fcc44086cb045e0bbc157401d803e00641118311001a029c07f801d006a18943d4888f03921af434482290d5100d6238846b11221f74277818503ae001c0b183eb00ee05d200ec22308e2182c00e804b0af6140406881dd000e08a401f401d88e22304003400d801a196c36b808d0db1003600e800d00a203fc020801d001a014400c885b0aea03fc01a804b011a1ca4029c8b90e2d012e337866b0b421992020c66d0e4e181445c8714803b003400f80190622123c142400d80a200640068035003a19bc36c872b0e2e216c04484c704d9007602a800d0032007c18887b1024e00d4073805101fe0b0c1b1846b012e07540d0801d011a216c03086570aea08bc127856901061164025401d8cda1c543ee851d030e1164020400d8032007c111800d0cde1b6439580530c4900360cd801f0032088c18887fb080a014400680ff069e01a4235807300ea03ac0748071012e075c0b1801d00da06f404782330159007600e866d0c46223c35d401d80320d34040801d0c15025e00c84ef09da2244468866c80eb01d433686230a8a1ea445081a10386072422c88330d0d01d623580ff0032020442d88d10c1613e42ba84ed03ba15a40ea81c3039211640d088330ca901ce00c859901021742036c80f03661442034c0750dad014600f801906222234247801f00321e8c04280690cde1b64395805104d901a600f826300320c442ab8127006a042417d82fd0f46060402580558cb6023436b404b8032015433687dd0a8a061c0d08041914a1a1a01ac5e90c0a02343034029819601b200fc029003e02ec07f803500d220bc020860700961ca2020c0ff00821b34063870880830d2c04d86d5008217d2034c069012d00d600f80190052049c08d848f08e202ec07f803500e6181c025c04b0e1901ce07f80730d9a031e03285fa80e70d2c020834b003217d42f0809b00e6150205dc0ff0cc617a4335804b86960106035818d1199007e01480410096010407f801900d2025c21788af105e112c00f80ff1106151404d84f70d621c0c37b85fb03ba06ac024401f803e17d204dc34b1106151427b84b903ba21f44458116812f181438586d7029a1caa034c0ed0032023430386d90e1a01a442d846911a201ac0c384c709f213b417087bf03ba0e040ea408d803202063dc8435041a030c1d5404b81ce) (ReplayFast.packedGroup 6 0x179c173864701de03ac0a482a500be0112009c00b00260d240008635016e18a43f888830a8a158c0654017891a007404d80190002163c2c98635002e01ba00cc0010032182200dc311069e002415e841f056e108c01580208033004c232800100de02dc3d487dd11420e3c0868891038607240c28459034223e4277862d018a00641f681d701ee052407980ef02c6060c058804e8027123404b40118fc218a2005c0010c8a0026004865f00120d443208067003a004c00580ed05620044040808680231904082834d08ca0d7c41284bd05b6149c072801080271bd4004c0010ca2004c0058067003a006c004840500de00042c78593002e18d423281cd0b22052431b810d009222842a2889111f2192422c81a109de0fb4188801f03ae01b40b1808f0129004e00080090bcd002e00580010012004c11185e68027026c005c61500ee0026009836b0132008c004802501ca002c06883510472015c03c82b101520b0c072878307420c641b181090f460ff417e8091007e034c1c1815702aa1282012c23906a20ac43d183fd00c610843c18253004a0172011c3fd024e2262009c02306ce004c000802700721bd401b80dd00021ab400a807d016d00de00080990076049c30a8839019200dc36e403b856203c409383a8804f01a4009c6290c8200e40448023004e194405b86350a8a1dc43f881a108b2004c45280fc804f00ec31c810d08d209b43f284c7030a061c277862f01ca009c0eb403b813202dc3ee85450ee21fc40c381a108b2070c3168019018a2294079804f01ed00e60638646804f03bc0b180d08047019c00e401b80f6008c0374015839e1ab2004c015000218a401c83fd02fe08b4152807f053609ac1088269065609040048015004e0004202801b0132049432886090c92012431b401b87fa05fc14d82a500fe09a41208009002a006c00085e702f601c201cc17f07fa0a94080848d0039009e09b80ab03fa038c00086290c1218d40e38026802b19041fe817f05360a94134822f0202123402181630cbe007437a8361016e0a0402382c10dd9002615283fd02fe0404246807f04d208bc14d822d02c600240cd8125016a005401c86410086197c00e86dd0c2a0d8401d80b70e5a0a0201cc0010c521824011c1c9004d0056011812503360054000862d0c52182401381c311c5009e00087a90c6d005601180150c8219e432f801d0dba185418787490d321ab200ac1c311c619e2004c009054a0ff40bf8101091a0a6c11680270072018400a85eb0cfa19ec33b865300d60cdc3394061813a027c36d86e10dbe01ac19b86be802b1b9c00a85f88073178c31e863b002a18aa013c009054a0ff40bf829b045a000431685e70c86191400ac039051900260cc82a507fa05fc134824104d6084417d82f5026e01840a481d1116200240b380270029018615283fd02fe049c03f404583a601141be815b083a02f202fc12700c2017c11581d3008a03e44568430820309ac13482f510d503fe138877a81fb00040e386088027000400940958292065c0c14019812a0062054c0a90031002e0058018817b02f400c406180c2006205dc0bb0031017e02f8018809b013400c40d781ae0062067c0cf003100860108018807f00fc00c405780ae006207dc8c1003102c6058801881ef106c00c40f588920062079c38d003101e603c801881df04ec00c40eb833e0062074c195003103961f2801880fb0eac44185450186158c03e40298f9600a2025c04b003101263d481c90091025609d81cd03690246048809480970244025406d812201b201ac0910069033e04880ce81c7024440740df81220e4a00ac091002903760d4800681b316d406ac0010b2103460b88018819b000431a40918b6e00042ca405b88ca0fea024c465068a0b0408688910fba012447c84ef00b6024200cc0190c65028e05186dc816f02dc36440bf8002179a053c07b0cf1004e0e2862c8013002400980bf00d9019e0338311014d032e0d687d680930d8402487e08153127c126816d10a101f64538566801f0a4c054400b801e002c09a81370ae601f41f2817080070c4c0fb80028153062c05440c780021baa05ec39502f102ae18a80aa805f09d401740bb88ca041c23f87a511d2075c0d0843507aa058c0dc40b98cbe20d437a40b7800218da059c349025d02be1738646805b02ac01640ad8aa607fc21440ab81f21532052c0010c89028e0008642814303c4324401d803a193a048c46b03ad016e02d818e8097064c048804a813f19740008626813b17dc00085e481370004304406f800218a200bc017064201ba04bc0010c9d021e078863e80ff09ac13482f506560dda03dc0010c5901d637880010c9901ce37780010c9501c6039807100e901ce039873480eb1cf404f875e80e71cdc051873880e3029404e873e803702cc00d406d8a220702031c25505ea223200bc0170f4a204c47940598552024c1fe837106560bd44154051912e14943f04049821a0ef2021c00106960d34374403d84620fcc13a803c80230b040248011065100f61af850d0a3615d43e4825a806300043764007800e00660008694800f01a4003807100da000435680ed003209240784019803203b40008311003a00f401886f10d9215243f0834b099e1b9c2bd88c10b421baa018c0ed0002049c2fc86f10a92))) (q (q (ReplayFast.packedGroup 5 0x4c375400b8016190437a801d0006197c0068075091e005401080350ede0a6415986eb024617e200ac731016e190408380030166079400c803b0dd5003605b800b0dea197c320801d00060d9c004802101ba001c00c8615001a02342fc400d8006002401080e906be19041a680b7020e11a415e800d024a009445a82c106560aa43758029046212e42b1852b09e2005405d4019816e000c47b80470049002e00e8003016e0004328800b0c52006c03a80090026006401082e70146191c143802a803702dc0008651000601942f3801b0042088c159809b0ede1f742088032803702dc08687310002000c05980510c8e20dc3044003803600043148003003a02dc00d800100e60cfc43286508037000c32080b70cbe007403987550de9000e03980b70006000405c4003804e006c03a8073016e18a4328808b10ca0a5444183690bce14d40014027803601cc32880b700ea028c147808b0c51006e03980b701b2009c000803f0ca218a4012886501160cf4010801b014609e4148864704c6179a01fc0010ca21f3c314403b8c2a20dc2fc403584de0d44000878506ea028c17a829304f617e442486ea8067016c3f0400b8016123a001c8870c8a07d43bf836d04fe009419c80030c8d003e320846b020a0d8409188830dd6141c256800f010a00cc1f684870aea15e4266811f05ca0bac178803501461e1c3c6822f0dce00de1a5850c806b0ec41498296806719041ad878b0dce020c051400f910612b4090800f0ee2133c05184590af60a7c41e881b06621de2018c0090dce197c2fc842f00a6028c1c886ea805b220c28381d100fa0074417802501ea03dc02683ad0066028c18382930436053c177814680570a943b7401b855a0c4c00d81f70766082a013c6ef01721902012c0310c91008e03a80a30762029a010c0a50dcd007e05f85f8803707dc2a881ef03f6111411d80de8033002c00c88070656227400086468033002c15b801300121dbc13b80a4802f07cc07f401380de002c00084050bce0af400283f70c1202840098643085e007402480b680270004004800b000a0af41fb80a1002601643234013800219140f9821504e2066c056877a8017002c246800906c6005c18c801300320b0c1a7801b001a036c18b83a901aa007c0738365006a025c00085e70c5202bc05b401f81b60d3c18c802c8033123400e8013002e0c64005835f000211941a485910c920b0431480190c5a02dc0868021003e0af41bb832b065e0aa432382310a5613c40ea81cf0182012c0d080d6803f000400f862880430004092801f8fba061c2f340198026005c00086290016123400480b70206) (ReplayFast.packedGroup 3 0x41c003835f08d6003430a800f0072197c2ae88a1098e133c174857b10360fb414e82ff004208bc01b400f8082197a006c35304460494417802100aa22d401282a7058200f401c4009800a01d4005800306ce02dc00480010dea17e4003865f0246220c01c84b3001a0c64073802d001e029a006c0010bf2197c09386150646038400687f70145003606180c911a60092004c641016e194400280750bce06343ee8628800b000c00580b7001210bc01080a3000a02640298039001a0e44314400d8006002c0028099016e000401840058016000c21780a30012008424680e9003e0af400283f7015a016401280170e2e)) (q (ReplayFast.packedGroup 2 0xa9c0818039014e008c0c4802e801b02dc00380010ca2001403a800d007216842bc84cd0021003600380b700021944235835f0012002c00180d901260a9c314810d0fc2223c26384cf019a15ec40d81a701f60fb401082ff04d608bc19a820f0686033c01240078012001403a800300160d9c05b86410dea) (ReplayFast.packedGroup 1 0x300160d4c00280750012001c0008651001a182418c8223024a0f1c1bb80210146)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14662 : (runProg 6 (evenMask 217) (s14662,get4 s14662 0) p14662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h78 h87 h91 h94 h95 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u31 := (R u95 Z1572 95)
  have u96 := (R u95 (R u91 (R u87 Z1603 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14662 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1779,(R u87 Z2832 87),(R (R Z4895 u60 60) u124 124)⟩,⟨(R Z298 u78 78),Z2058,(R Z3209 u94 94),(R (R Z5405 u60 60) u124 124)⟩,⟨Z615,(R u107 Z2241 107),Z3619,(R (R (R Z5815 u60 60) u124 124) u127 127)⟩,⟨(R u95 (R u87 Z1191 87) 95),(R u49 Z2496 49),(R (R Z4038 u60 60) u124 124),(R u95 (R u87 Z1191 87) 95)⟩⟩,⟨⟨(R u65 Z66 65),Z1875,Z2881,(R (R Z5051 u60 60) u124 124)⟩,⟨Z359,Z2081,Z3327,(R (R (R Z5496 u22 22) u60 60) u124 124)⟩,⟨(R (R Z748 u16 16) u31 31),(R u45 Z2301 45),Z3686,(R (R Z5863 u60 60) u124 124)⟩,⟨Z1254,(R u113 Z2558 113),(R (R (R Z4357 u22 22) u60 60) u124 124),Z1254⟩⟩,⟨⟨Z176,(R u109 Z1931 109),(R Z2968 u60 60),(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124)⟩,⟨Z455,(R u45 (R u43 Z2103 43) 45),Z3456,(R (R Z5709 u93 93) u96 96)⟩,⟨Z924,(R u45 Z2333 45),Z3765,(R Z7308 u16 16)⟩,⟨(R u91 Z1410 91),(R Z2676 u124 124),(R (R Z4683 u60 60) u124 124),(R u91 Z1410 91)⟩⟩,⟨⟨Z244,Z2021,(R u107 (R u91 Z3045 91) 107),(R (R (R Z5282 u60 60) u79 79) u124 124)⟩,⟨(R u43 Z519 43),(R u43 Z2210 43),Z3553,(R (R Z5760 u96 96) u127 127)⟩,⟨Z1041,(R u45 (R u43 Z2395 43) 45),Z3868,(R (R (R Z7659 u30 30) u64 64) u94 94)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z2774,(R (R Z4748 u60 60) u124 124),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u107 Z1815 107),Z2843,(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨Z309,Z2063,(R (R Z3236 u31 31) u64 64),(R (R (R Z5416 u60 60) u124 124) u127 127)⟩,⟨(R u45 Z631 45),(R u43 Z2246 43),Z3653,(R (R Z5832 u60 60) u124 124)⟩,⟨Z1219,(R u113 Z2508 113),(R (R Z4111 u60 60) u124 124),Z1219⟩⟩,⟨⟨(R u65 Z70 65),Z1886,Z2892,(R (R (R (R Z5070 u60 60) u78 78) u79 79) u124 124)⟩,⟨(R Z378 u16 16),Z2085,Z3384,(R (R (R (R Z5507 u22 22) u60 60) u124 124) u127 127)⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),(R u45 Z2312 45),Z3715,(R (R (R Z5870 u60 60) u124 124) u127 127)⟩,⟨Z1307,(R u113 Z2616 113),(R (R Z4457 u60 60) u124 124),Z1307⟩⟩,⟨⟨Z185,Z1965,Z2989,(R (R (R Z5180 u60 60) u78 78) u124 124)⟩,⟨Z472,(R u109 (R u107 Z2141 107) 109),Z3463,(R (R (R (R Z5714 u60 60) u93 93) u96 96) u124 124)⟩,⟨(R u91 (R u87 Z967 87) 91),(R u45 Z2337 45),Z3811,(R Z7340 u16 16)⟩,⟨Z1430,(R u49 Z2682 49),(R (R Z4699 u60 60) u124 124),Z1430⟩⟩,⟨⟨Z258,Z2046,(R u45 Z3115 45),(R (R (R Z5304 u60 60) u79 79) u124 124)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u43 Z2217 43),Z3582,(R Z5766 u96 96)⟩,⟨(R Z1093 u93 93),Z2446,Z3876,(R (R Z7782 u30 30) u94 94)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z2778,(R (R (R Z4781 u60 60) u79 79) u124 124),(R u49 (R u1 Z1697 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z1828 107),Z2850,(R (R Z4988 u60 60) u124 124)⟩,⟨(R u87 Z332 87),Z2067,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5458 u22 22) u93 93)⟩,⟨Z676,(R u107 Z2269 107),Z3671,(R (R Z5844 u60 60) u124 124)⟩,⟨(R u87 Z1228 87),(R u113 Z2518 113),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u87 Z1228 87)⟩⟩,⟨⟨(R u65 Z118 65),(R u45 Z1892 45),(R u113 Z2928 113),(R (R (R Z5091 u22 22) u78 78) u93 93)⟩,⟨Z385,Z2089,Z3418,(R (R Z5629 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2322 109),Z3741,(R (R (R Z6597 u30 30) u64 64) u94 94)⟩,⟨Z1323,Z2647,(R (R (R Z4543 u60 60) u93 93) u124 124),Z1323⟩⟩,⟨⟨Z190,Z1992,(R Z2993 u124 124),(R (R (R (R Z5191 u60 60) u78 78) u124 124) u127 127)⟩,⟨Z488,Z2177,Z3488,(R (R (R Z5740 u60 60) u93 93) u124 124)⟩,⟨Z1006,(R u109 Z2357 109),Z3829,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94)⟩,⟨(R u91 Z1447 91),(R u49 Z2700 49),(R (R Z4722 u60 60) u124 124),(R u91 Z1447 91)⟩⟩,⟨⟨Z277,Z2050,Z3158,(R (R (R Z5324 u22 22) u60 60) u124 124)⟩,⟨(R Z587 u16 16),(R u43 Z2223 43),Z3595,(R (R (R Z5783 u60 60) u96 96) u124 124)⟩,⟨(R Z1143 u94 94),(R (R Z2460 u16 16) u64 64),Z3880,(R (R Z7787 u30 30) u94 94)⟩,⟨Z1731,Z2792,(R (R (R Z4810 u22 22) u60 60) u124 124),Z1731⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1859,(R Z2865 u64 64),(R (R Z5039 u60 60) u124 124)⟩,⟨Z353,Z2077,Z3321,(R Z5481 u22 22)⟩,⟨(R (R Z695 u16 16) u30 30),(R u107 Z2275 107),Z3680,(R (R Z5854 u60 60) u124 124)⟩,⟨(R u87 Z1234 87),(R u113 Z2550 113),(R (R (R Z4242 u60 60) u79 79) u124 124),(R u87 Z1234 87)⟩⟩,⟨⟨Z160,(R u109 Z1918 109),Z2953,(R (R (R Z5147 u78 78) u93 93) u127 127)⟩,⟨Z404,Z2093,Z3451,(R (R Z5647 u60 60) u124 124)⟩,⟨(R Z905 u22 22),Z2329,Z3760,(R (R Z7003 u30 30) u94 94)⟩,⟨(R Z1356 u94 94),Z2667,(R (R Z4612 u60 60) u124 124),(R Z1356 u94 94)⟩⟩,⟨⟨(R u1 Z206 1),Z2006,Z2999,(R (R (R Z5244 u60 60) u79 79) u124 124)⟩,⟨Z500,Z2203,Z3519,(R (R (R (R Z5751 u60 60) u93 93) u124 124) u127 127)⟩,⟨Z1036,(R u109 Z2363 109),Z3847,(R Z7433 u64 64)⟩,⟨(R Z1492 u31 31),Z2748,(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z1492 u31 31)⟩⟩,⟨⟨Z292,Z2054,(R (R Z3184 u30 30) u64 64),(R (R (R Z5379 u60 60) u96 96) u124 124)⟩,⟨Z602,(R u107 Z2230 107),Z3615,(R (R Z5804 u60 60) u124 124)⟩,⟨(R Z1147 u94 94),Z2484,Z3885,(R (R (R Z7793 u30 30) u64 64) u94 94)⟩,⟨Z1769,(R u87 Z2817 87),(R (R (R Z4865 u60 60) u96 96) u124 124),Z1769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1780,(R Z2834 u127 127),(R (R Z4898 u60 60) u124 124)⟩,⟨(R Z299 u78 78),Z2059,(R Z3210 u94 94),(R (R Z5409 u60 60) u124 124)⟩,⟨Z616,Z2242,Z3620,(R (R Z5820 u60 60) u124 124)⟩,⟨(R u87 Z1197 87),(R u49 Z2505 49),(R (R Z4039 u60 60) u124 124),(R u87 Z1197 87)⟩⟩,⟨⟨(R u65 Z67 65),Z1879,Z2886,(R (R Z5054 u60 60) u124 124)⟩,⟨Z363,Z2082,Z3337,(R (R (R Z5500 u22 22) u60 60) u124 124)⟩,⟨(R (R Z749 u16 16) u31 31),(R u45 Z2309 45),Z3707,(R (R Z5866 u60 60) u124 124)⟩,⟨(R Z1278 u27 27),(R u49 Z2588 49),(R (R (R Z4358 u22 22) u60 60) u124 124),(R Z1278 u27 27)⟩⟩,⟨⟨Z178,Z1949,(R Z2970 u60 60),(R (R (R Z5162 u60 60) u78 78) u124 124)⟩,⟨Z459,(R u109 (R u107 Z2129 107) 109),Z3458,(R (R Z5710 u93 93) u96 96)⟩,⟨Z926,(R u45 Z2334 45),Z3769,(R (R (R Z7334 u16 16) u30 30) u94 94)⟩,⟨Z1413,(R Z2678 u124 124),(R (R Z4684 u60 60) u124 124),Z1413⟩⟩,⟨⟨Z247,Z2022,Z3105,(R (R (R Z5289 u60 60) u79 79) u124 124)⟩,⟨(R u43 Z525 43),(R u43 Z2213 43),Z3557,(R Z5761 u96 96)⟩,⟨Z1042,(R u109 (R u107 Z2409 107) 109),Z3873,(R (R (R Z7740 u30 30) u64 64) u94 94)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z2775,(R (R Z4758 u78 78) u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u107 Z1818 107),Z2844,(R (R (R Z4934 u60 60) u79 79) u124 124)⟩,⟨Z318,Z2064,(R Z3237 u31 31),(R (R (R Z5440 u22 22) u60 60) u124 124)⟩,⟨(R u45 Z633 45),(R u43 Z2247 43),Z3654,(R (R Z5835 u60 60) u124 124)⟩,⟨Z1220,(R u113 Z2509 113),(R (R Z4112 u60 60) u124 124),Z1220⟩⟩,⟨⟨(R u65 Z71 65),Z1888,(R u49 Z2898 49),(R (R Z5078 u78 78) u96 96)⟩,⟨(R Z379 u16 16),Z2086,Z3385,(R (R (R Z5605 u60 60) u93 93) u124 124)⟩,⟨(R (R (R Z827 u78 78) u79 79) u96 96),(R u109 Z2315 109),Z3733,(R (R (R Z5872 u60 60) u124 124) u127 127)⟩,⟨Z1310,(R u113 Z2617 113),(R (R Z4459 u60 60) u124 124),Z1310⟩⟩,⟨⟨Z186,Z1967,Z2990,(R (R (R Z5184 u60 60) u78 78) u124 124)⟩,⟨Z477,Z2155,Z3464,(R (R (R Z5722 u60 60) u93 93) u124 124)⟩,⟨(R u91 Z970 91),(R u45 Z2338 45),Z3823,(R (R (R Z7365 u16 16) u30 30) u94 94)⟩,⟨(R (R Z1437 u27 27) u60 60),(R u49 Z2687 49),(R (R Z4700 u60 60) u124 124),(R (R Z1437 u27 27) u60 60)⟩⟩,⟨⟨Z262,Z2047,(R u45 Z3121 45),(R (R (R Z5307 u60 60) u79 79) u124 124)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u43 Z2218 43),Z3586,(R (R (R Z5771 u60 60) u96 96) u124 124)⟩,⟨Z1127,(R Z2457 u16 16),Z3877,(R (R Z7783 u30 30) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z2780,(R Z4789 u96 96),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1833,Z2852,(R (R (R Z5009 u60 60) u93 93) u124 124)⟩,⟨(R u87 Z336 87),Z2068,(R (R Z3316 u96 96) u124 124),(R (R (R (R Z5461 u22 22) u60 60) u93 93) u124 124)⟩,⟨(R (R Z692 u16 16) u30 30),(R u107 Z2270 107),Z3672,(R (R Z5847 u60 60) u124 124)⟩,⟨(R u87 Z1230 87),(R u113 Z2521 113),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u87 Z1230 87)⟩⟩,⟨⟨Z141,(R u45 Z1899 45),Z2942,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124)⟩,⟨Z390,Z2090,Z3432,(R (R Z5635 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2323 109),Z3756,(R (R Z6850 u30 30) u94 94)⟩,⟨Z1353,Z2660,(R (R (R Z4544 u60 60) u93 93) u124 124),Z1353⟩⟩,⟨⟨(R u1 Z195 1),Z1993,(R Z2994 u124 124),(R (R Z5198 u79 79) u96 96)⟩,⟨Z489,Z2178,Z3498,(R (R (R Z5744 u60 60) u93 93) u124 124)⟩,⟨Z1007,(R u109 Z2358 109),Z3830,(R Z7388 u16 16)⟩,⟨Z1453,(R u113 Z2719 113),(R (R Z4723 u60 60) u124 124),Z1453⟩⟩,⟨⟨Z285,Z2051,(R (R Z3180 u30 30) u64 64),(R (R Z5363 u93 93) u96 96)⟩,⟨(R Z588 u16 16),(R u43 Z2224 43),Z3596,(R (R (R Z5786 u60 60) u96 96) u124 124)⟩,⟨Z1144,Z2481,Z3881,(R (R Z7788 u30 30) u94 94)⟩,⟨Z1742,Z2795,(R (R Z4835 u60 60) u124 124),Z1742⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1862,Z2868,(R (R Z5044 u60 60) u124 124)⟩,⟨Z354,Z2078,Z3322,(R Z5484 u22 22)⟩,⟨(R (R Z697 u16 16) u30 30),(R u107 Z2277 107),Z3682,(R (R Z5857 u60 60) u124 124)⟩,⟨(R u87 Z1237 87),(R u113 Z2551 113),(R (R (R Z4243 u60 60) u79 79) u124 124),(R u87 Z1237 87)⟩⟩,⟨⟨Z161,(R u109 Z1924 109),Z2963,(R (R Z5148 u78 78) u96 96)⟩,⟨(R u1 Z408 1),Z2094,Z3452,(R (R Z5650 u60 60) u124 124)⟩,⟨Z920,(R u45 Z2330 45),Z3762,(R Z7021 u64 64)⟩,⟨(R Z1359 u94 94),Z2670,(R (R Z4640 u60 60) u124 124),(R Z1359 u94 94)⟩⟩,⟨⟨(R u1 Z213 1),Z2017,(R u43 Z3011 43),(R (R (R (R Z5265 u60 60) u79 79) u93 93) u124 124)⟩,⟨Z501,Z2204,Z3521,(R Z5753 u96 96)⟩,⟨Z1037,(R u45 (R u43 Z2383 43) 45),Z3854,(R (R (R Z7538 u30 30) u64 64) u94 94)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z2757 u22 22),(R (R (R Z4727 u60 60) u124 124) u127 127),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩⟩,⟨⟨(R Z294 u78 78),Z2055,Z3195,(R Z5380 u96 96)⟩,⟨Z608,(R u107 Z2238 107),Z3616,(R (R Z5808 u60 60) u124 124)⟩,⟨(R u95 (R u87 Z1176 87) 95),Z2485,Z3886,(R Z7822 u64 64)⟩,⟨Z1771,(R u87 Z2820 87),(R (R Z4880 u60 60) u124 124),Z1771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1781,Z2840,(R (R Z4901 u60 60) u124 124)⟩,⟨Z300,Z2061,(R (R Z3234 u31 31) u64 64),(R (R Z5412 u60 60) u124 124)⟩,⟨(R u45 Z622 45),(R u43 Z2243 43),Z3637,(R (R Z5825 u60 60) u124 124)⟩,⟨Z1201,(R u113 Z2506 113),(R (R Z4040 u60 60) u124 124),Z1201⟩⟩,⟨⟨(R u65 Z68 65),Z1884,Z2888,(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨Z369,Z2083,Z3372,(R (R (R Z5503 u22 22) u60 60) u124 124)⟩,⟨Z821,(R u45 Z2310 45),Z3708,(R (R (R Z5867 u60 60) u124 124) u127 127)⟩,⟨(R u91 Z1283 91),(R u113 Z2603 113),(R (R (R Z4359 u22 22) u60 60) u124 124),(R u91 Z1283 91)⟩⟩,⟨⟨Z181,Z1953,Z2978,(R (R (R Z5169 u60 60) u78 78) u124 124)⟩,⟨Z466,(R u109 (R u107 Z2139 107) 109),Z3460,(R (R Z5711 u93 93) u96 96)⟩,⟨(R (R Z958 u23 23) u27 27),(R u45 Z2335 45),Z3773,(R Z7338 u16 16)⟩,⟨Z1424,(R Z2679 u124 124),(R (R Z4697 u60 60) u124 124),Z1424⟩⟩,⟨⟨Z249,Z2043,(R u45 Z3108 45),(R (R (R Z5295 u60 60) u79 79) u124 124)⟩,⟨(R u43 Z530 43),(R u43 Z2214 43),Z3560,(R Z5764 u96 96)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u109 (R u107 Z2419 107) 109),Z3874,(R (R Z7776 u30 30) u94 94)⟩,⟨Z1678,Z2776,(R Z4759 u78 78),Z1678⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u107 Z1819 107),Z2846,(R (R Z4949 u60 60) u124 124)⟩,⟨(R Z323 u23 23),Z2065,Z3304,(R (R Z5455 u22 22) u93 93)⟩,⟨(R u45 Z634 45),(R u43 Z2249 43),Z3665,(R (R (R Z5836 u60 60) u124 124) u127 127)⟩,⟨Z1221,(R u113 Z2513 113),(R (R Z4132 u22 22) u78 78),Z1221⟩⟩,⟨⟨(R u1 Z89 1),Z1889,(R u49 Z2902 49),(R (R (R Z5085 u60 60) u78 78) u124 124)⟩,⟨Z380,Z2087,Z3392,(R (R (R Z5614 u60 60) u96 96) u124 124)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2316 109),Z3735,(R (R Z5993 u30 30) u94 94)⟩,⟨Z1311,Z2628,(R (R Z4460 u60 60) u124 124),Z1311⟩⟩,⟨⟨Z187,Z1990,Z2991,(R (R (R Z5187 u60 60) u78 78) u124 124)⟩,⟨Z478,Z2175,Z3465,(R (R (R Z5729 u60 60) u93 93) u124 124)⟩,⟨(R u91 (R u87 Z979 87) 91),(R u45 Z2339 45),Z3825,(R (R (R Z7366 u16 16) u30 30) u94 94)⟩,⟨(R u91 Z1441 91),(R u49 Z2688 49),(R (R Z4712 u60 60) u124 124),(R u91 Z1441 91)⟩⟩,⟨⟨(R Z270 u22 22),Z2048,(R u109 Z3137 109),(R (R (R Z5310 u60 60) u79 79) u124 124)⟩,⟨Z565,(R u43 Z2221 43),Z3589,(R (R (R Z5776 u60 60) u96 96) u124 124)⟩,⟨Z1140,(R (R Z2458 u16 16) u64 64),Z3878,(R (R Z7784 u30 30) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z2787,(R (R Z4796 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1837,Z2853,(R (R (R Z5018 u60 60) u96 96) u124 124)⟩,⟨(R u87 Z342 87),Z2069,Z3317,(R (R (R (R Z5470 u22 22) u60 60) u96 96) u124 124)⟩,⟨(R Z693 u16 16),(R u107 Z2272 107),Z3675,(R (R Z5850 u60 60) u124 124)⟩,⟨(R u87 Z1231 87),(R u49 Z2527 49),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u87 Z1231 87)⟩⟩,⟨⟨Z148,(R u45 Z1904 45),Z2946,(R (R (R Z5124 u60 60) u78 78) u124 124)⟩,⟨Z402,Z2091,Z3433,(R (R Z5640 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2325 109),Z3758,(R (R Z6892 u30 30) u94 94)⟩,⟨(R Z1354 u94 94),Z2661,(R (R (R Z4578 u60 60) u96 96) u124 124),(R Z1354 u94 94)⟩⟩,⟨⟨(R u1 Z200 1),Z1994,(R Z2995 u124 124),(R (R (R Z5205 u60 60) u79 79) u124 124)⟩,⟨Z495,Z2180,Z3506,(R (R (R Z5747 u60 60) u93 93) u124 124)⟩,⟨Z1030,(R u109 Z2360 109),Z3831,(R Z7389 u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),Z2734,(R (R Z4724 u60 60) u124 124),(R (R Z1489 u30 30) u31 31)⟩⟩,⟨⟨Z286,Z2052,(R (R Z3181 u30 30) u64 64),(R (R (R Z5370 u60 60) u93 93) u124 124)⟩,⟨(R Z590 u16 16),(R u107 Z2228 107),Z3613,(R (R (R (R Z5787 u60 60) u96 96) u124 124) u127 127)⟩,⟨(R Z1145 u94 94),Z2482,Z3882,(R (R (R Z7790 u30 30) u64 64) u94 94)⟩,⟨Z1754,(R Z2810 u23 23),(R (R (R Z4856 u60 60) u93 93) u124 124),Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1863,Z2877,Z5045⟩,⟨Z356,Z2079,Z3325,(R (R (R Z5485 u22 22) u60 60) u124 124)⟩,⟨(R Z746 u16 16),(R u45 Z2299 45),Z3683,(R (R Z5860 u60 60) u124 124)⟩,⟨Z1239,(R u113 Z2554 113),(R (R (R Z4244 u60 60) u79 79) u124 124),Z1239⟩⟩,⟨⟨Z172,(R u109 Z1925 109),Z2964,(R (R Z5149 u78 78) u96 96)⟩,⟨(R u1 Z414 1),Z2095,Z3454,(R (R (R Z5651 u60 60) u124 124) u127 127)⟩,⟨Z922,(R u45 Z2331 45),Z3763,(R (R Z7109 u30 30) u94 94)⟩,⟨(R u95 (R u91 Z1403 91) 95),Z2673,(R (R Z4664 u60 60) u124 124),(R u95 (R u91 Z1403 91) 95)⟩⟩,⟨⟨(R u65 Z221 65),Z2018,(R u43 Z3016 43),(R (R Z5268 u79 79) u96 96)⟩,⟨Z505,Z2205,Z3524,(R (R (R Z5758 u60 60) u96 96) u124 124)⟩,⟨Z1038,(R u45 (R u43 Z2393 43) 45),Z3861,(R (R Z7599 u30 30) u94 94)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z2768,(R (R (R Z4728 u60 60) u124 124) u127 127),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z2056,(R Z3206 u94 94),(R (R Z5381 u96 96) u127 127)⟩,⟨Z613,(R u107 Z2239 107),Z3617,(R (R Z5811 u60 60) u124 124)⟩,⟨(R u95 (R u87 Z1183 87) 95),Z2486,(R (R Z3962 u60 60) u124 124),(R Z7826 u64 64)⟩,⟨Z1775,(R u87 Z2823 87),(R (R Z4886 u60 60) u124 124),Z1775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z1789 43),Z2841,(R (R (R Z4902 u60 60) u124 124) u127 127)⟩,⟨Z305,Z2062,(R (R Z3235 u31 31) u64 64),(R (R Z5415 u60 60) u124 124)⟩,⟨(R u45 Z628 45),(R u43 Z2244 43),Z3652,(R (R Z5829 u60 60) u124 124)⟩,⟨Z1218,(R u113 Z2507 113),(R (R Z4109 u60 60) u124 124),Z1218⟩⟩,⟨⟨(R u65 Z69 65),Z1885,Z2889,(R (R Z5064 u78 78) u79 79)⟩,⟨(R Z377 u16 16),Z2084,Z3378,(R (R (R Z5506 u22 22) u60 60) u124 124)⟩,⟨(R (R (R Z824 u78 78) u79 79) u96 96),(R u45 Z2311 45),Z3710,(R (R Z5869 u60 60) u124 124)⟩,⟨(R u91 Z1284 91),(R u113 Z2604 113),(R (R (R Z4360 u22 22) u60 60) u124 124),(R u91 Z1284 91)⟩⟩,⟨⟨Z184,Z1964,Z2979,(R (R (R Z5175 u60 60) u78 78) u124 124)⟩,⟨Z471,(R u109 (R u107 Z2140 107) 109),Z3462,(R (R Z5713 u93 93) u96 96)⟩,⟨(R Z960 u27 27),(R u45 Z2336 45),Z3810,(R Z7339 u16 16)⟩,⟨Z1425,(R Z2680 u124 124),(R (R Z4698 u60 60) u124 124),Z1425⟩⟩,⟨⟨Z256,Z2044,(R u45 Z3113 45),(R (R (R Z5300 u60 60) u79 79) u124 124)⟩,⟨(R u107 (R u91 Z548 91) 107),(R u43 Z2216 43),Z3581,(R (R (R Z5765 u60 60) u96 96) u124 124)⟩,⟨(R u87 Z1071 87),Z2435,Z3875,(R (R (R Z7781 u30 30) u64 64) u94 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z2777,(R (R (R Z4765 u60 60) u78 78) u124 124),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u107 Z1827 107),Z2847,(R (R (R Z4963 u22 22) u60 60) u124 124)⟩,⟨(R u87 Z329 87),Z2066,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z5456 u22 22) u93 93)⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R u43 Z2251 43),Z3670,(R (R Z5840 u60 60) u124 124)⟩,⟨(R (R Z1224 u22 22) u23 23),(R u113 Z2516 113),(R (R (R Z4177 u60 60) u78 78) u124 124),(R (R Z1224 u22 22) u23 23)⟩⟩,⟨⟨(R u1 Z100 1),Z1890,(R u49 Z2908 49),(R (R Z5087 u78 78) u127 127)⟩,⟨Z382,Z2088,Z3395,(R (R Z5622 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2317 109),Z3739,(R (R Z6577 u30 30) u94 94)⟩,⟨Z1317,Z2634,(R (R (R Z4541 u60 60) u93 93) u124 124),Z1317⟩⟩,⟨⟨Z189,Z1991,Z2992,(R (R (R Z5190 u60 60) u78 78) u124 124)⟩,⟨Z483,Z2176,Z3467,(R (R (R Z5735 u60 60) u93 93) u124 124)⟩,⟨Z994,(R u109 Z2356 109),Z3826,(R (R (R Z7368 u16 16) u30 30) u94 94)⟩,⟨(R u91 Z1442 91),(R u49 Z2694 49),(R (R Z4721 u60 60) u124 124),(R u91 Z1442 91)⟩⟩,⟨⟨Z276,Z2049,(R (R Z3153 u93 93) u127 127),(R (R (R (R Z5311 u60 60) u79 79) u124 124) u127 127)⟩,⟨(R Z586 u16 16),(R u43 Z2222 43),Z3591,(R (R (R Z5780 u60 60) u96 96) u124 124)⟩,⟨(R Z1142 u94 94),(R (R Z2459 u16 16) u64 64),Z3879,(R (R (R Z7786 u30 30) u64 64) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z2789,(R (R Z4802 u22 22) u93 93),(R u113 (R u65 Z1723 65) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1858,(R Z2864 u64 64),(R (R Z5033 u60 60) u124 124)⟩,⟨(R u87 Z345 87),Z2076,Z3319,(R (R (R Z5478 u22 22) u60 60) u124 124)⟩,⟨(R (R Z694 u16 16) u30 30),(R u107 Z2273 107),Z3677,(R (R (R Z5851 u60 60) u124 124) u127 127)⟩,⟨(R u87 Z1233 87),(R u49 Z2530 49),(R (R (R Z4241 u60 60) u79 79) u124 124),(R u87 Z1233 87)⟩⟩,⟨⟨Z159,Z1913,Z2952,(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124)⟩,⟨Z403,Z2092,Z3434,(R (R Z5644 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2328 109),Z3759,(R (R Z6973 u30 30) u94 94)⟩,⟨(R Z1355 u94 94),Z2664,(R (R (R Z4580 u60 60) u96 96) u124 124),(R Z1355 u94 94)⟩⟩,⟨⟨(R u1 Z201 1),Z1995,(R Z2998 u124 124),(R (R (R (R Z5219 u22 22) u60 60) u79 79) u124 124)⟩,⟨Z499,Z2202,Z3517,(R (R (R Z5750 u60 60) u93 93) u124 124)⟩,⟨Z1031,(R u109 Z2361 109),Z3842,(R Z7392 u16 16)⟩,⟨(R (R Z1490 u30 30) u31 31),Z2736,(R (R (R Z4725 u60 60) u124 124) u127 127),(R (R Z1490 u30 30) u31 31)⟩⟩,⟨⟨Z289,Z2053,(R (R Z3182 u30 30) u64 64),(R Z5374 u96 96)⟩,⟨(R Z591 u16 16),(R u107 Z2229 107),Z3614,(R (R Z5793 u60 60) u124 124)⟩,⟨(R Z1146 u94 94),Z2483,Z3884,(R (R Z7791 u30 30) u94 94)⟩,⟨Z1768,Z2816,(R Z4859 u96 96),Z1768⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1870,Z2880,(R (R Z5048 u60 60) u124 124)⟩,⟨Z357,Z2080,Z3326,(R (R (R Z5491 u22 22) u60 60) u124 124)⟩,⟨(R (R Z747 u16 16) u31 31),(R u45 Z2300 45),Z3684,(R (R (R Z5861 u60 60) u124 124) u127 127)⟩,⟨Z1240,(R u113 Z2556 113),(R (R Z4304 u60 60) u124 124),Z1240⟩⟩,⟨⟨Z175,(R u109 Z1930 109),Z2965,(R (R Z5151 u78 78) u96 96)⟩,⟨(R u65 Z440 65),Z2100,Z3455,(R (R Z5708 u93 93) u96 96)⟩,⟨Z923,(R u45 Z2332 45),Z3764,(R (R Z7139 u30 30) u94 94)⟩,⟨(R u95 (R u91 Z1404 91) 95),(R Z2675 u124 124),(R (R Z4681 u60 60) u124 124),(R u95 (R u91 Z1404 91) 95)⟩⟩,⟨⟨(R u65 Z226 65),Z2020,(R u107 (R u91 Z3041 91) 107),(R (R (R (R Z5274 u60 60) u79 79) u96 96) u124 124)⟩,⟨(R Z506 u78 78),Z2206,Z3546,(R Z5759 u96 96)⟩,⟨Z1040,(R u45 (R u43 Z2394 43) 45),Z3866,(R (R Z7654 u30 30) u94 94)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z2769,(R Z4732 u127 127),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z2057,(R Z3208 u94 94),(R (R Z5394 u60 60) u124 124)⟩,⟨Z614,(R u107 Z2240 107),Z3618,(R (R Z5814 u60 60) u124 124)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R u49 Z2495 49),(R (R Z4037 u60 60) u124 124),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1778,(R u87 Z2829 87),(R (R Z4891 u60 60) u124 124),Z1778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14662 ok14662)
