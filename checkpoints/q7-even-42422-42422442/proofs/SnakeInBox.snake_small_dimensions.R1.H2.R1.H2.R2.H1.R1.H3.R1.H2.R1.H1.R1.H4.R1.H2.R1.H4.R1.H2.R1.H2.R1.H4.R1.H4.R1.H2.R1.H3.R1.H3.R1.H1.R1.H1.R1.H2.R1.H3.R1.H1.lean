import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s37945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121131113) (lf 1071971070053826574) (lf 57349)) (node (lf 1351717) (lf 17046683683) (lf 1071971073275052094) (lf 1351717)) (node (lf 35737953558553) (lf 756691602709479454) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 116009885630506) (lf 1777863) (lf 1777863))) (node (node (lf 92918464454791) (lf 3252619) (lf 9002758795676143108132) (lf 92918464454791)) (node (lf 128104447402121) (lf 7379454313390888255504) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356146207) (lf 6641611587432091074604) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 116011228299326) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 3506485) (lf 882796790993584166) (lf 96216999387275)) (node (lf 61027123601455) (lf 819738698957897752) (lf 61027123601455) (lf 61027123601455)) (node (lf 97926681079912863791333380) (lf 9150539922645040398388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579047833768) (lf 936852085713371144) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 810731505810817156) (lf 3260777) (lf 103361341259824) (lf 810731505810817156)) (node (lf 133052988022930) (lf 136351119769646) (lf 133052988022930) (lf 133052988022930)) (node (lf 8117504253868195217548) (lf 122604942622732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194609) (lf 76973062094860) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1204363) (lf 8523833403) (lf 8781397857995132813332) (lf 1204363)) (node (lf 810742502202318980) (lf 954870334929666092) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 94300641405253634983526424) (lf 819741997492781086) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711885001) (lf 1071972721200316458) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454317793767399558) (lf 3260685) (lf 1071946878650023972) (lf 7379454317793767399558)) (node (lf 96218878664843) (lf 7084360451406527102992) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200686117047) (lf 7600878308063751618604) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241445) (lf 134155384815724) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600842271574581174406) (lf 3244349) (lf 846770192460939306) (lf 7600842271574581174406)) (node (lf 131403384971407) (lf 95668115193886) (lf 131403384971407) (lf 131403384971407)) (node (lf 13490512007) (lf 8855355995265201438784) (lf 13490512007) (lf 13490512007)) (node (lf 110016824881924623630630988) (lf 6567680478356856487948) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282224791) (lf 3195253) (lf 134148204101680) (lf 12282224791)) (node (lf 31339638464533) (lf 109963377180726) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297862) (lf 1044957718626762766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 8781496932788888633356) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000343173) (lf 1139548161054572732) (lf 1098959680723877908) (lf 10000343173)) (node (lf 100616656707719) (lf 954875284275494988) (lf 100616656707719) (lf 100616656707719)) (node (lf 94905178124557991190806554) (lf 774711498777133096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 130856849883184) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 3522847) (lf 1071946878650089508) (lf 13624500363)) (node (lf 59926403964965) (lf 98966247473176) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356260913) (lf 7822230230848925761582) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911047) (lf 6125057697579801018376) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697043081) (lf 3375437) (lf 1071950177184972842) (lf 114908697043081)) (node (lf 35737416622097) (lf 100066832859176) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912455598217) (lf 1004380791356112904) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332567638062) (lf 6125057699778824273932) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 118757524668552) (lf 3506559) (lf 1098976173398786098) (lf 118757524668552)) (node (lf 103915996881045) (lf 113262583201856) (lf 103915996881045) (lf 103915996881045)) (node (lf 941365585509941392) (lf 1004396186398179364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664576181) (lf 6936714440123032567822) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208302727) (lf 1040509) (lf 1098992668220751892) (lf 11208302727)) (node (lf 57727649128487) (lf 100065222246416) (lf 57727649128487) (lf 57727649128487)) (node (lf 139101174472885) (lf 9150404808059149271080) (lf 139101174472885) (lf 139101174472885)) (node (lf 843877) (lf 14160855096) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3244331) (lf 6567806593440074252326) (lf 112711552835717)) (node (lf 103915460059277) (lf 9150341748868272947224) (lf 103915460059277) (lf 103915460059277)) (node (lf 532529) (lf 9371873826633658515502) (lf 532529) (lf 532529)) (node (lf 136904835915945) (lf 74770549178376) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 882803388063301680) (lf 7748434236364146507923)) (node (lf 91882494649641645356941328) (lf 112161729380396) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15772262603) (lf 950340894631034892) (lf 15772262603) (lf 15772262603)) (node (lf 140203773255855) (lf 747674511205515276) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 999903581552459918) (lf 13087703092) (lf 1071984262045827128) (lf 999903581552459918)) (node (lf 93696104730989123407757334) (lf 131955220676686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 1071979317867429924) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 78072573722638) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 90119) (lf 13872496543863466164280) (lf 738671705970737172) (lf 90119)) (node (lf 88255274414894044227608610) (lf 819741998096760862) (lf 1098992671441977412) (lf 88255274414894044227608610)) (node (lf 66524279136281) (lf 6641602572536254922782) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 116009885696042) (lf 2023635) (lf 2023635))) (node (node (lf 92918464454789) (lf 3350935) (lf 6936741473815424745508) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 6420241635954756255760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 34638576148511) (lf 7822203208151649861676) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315726437) (lf 122609506746436) (lf 7315726437) (lf 7315726437))) (node (node (lf 113809185431687) (lf 3424567) (lf 1098969576328593446) (lf 113809185431687)) (node (lf 61026049810471) (lf 864774695634288664) (lf 61026049810471) (lf 61026049810471)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742763) (lf 9002857859474782650376) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087049461892) (lf 3195245) (lf 104460852903984) (lf 954862087049461892)) (node (lf 31339638579237) (lf 12080070708) (lf 31339638579237) (lf 31339638579237)) (node (lf 990906280989720716) (lf 1004392886386851854) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175186152) (lf 801717706734059532) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 1089541) (lf 17114816755) (lf 936842190913880084) (lf 1089541)) (node (lf 1026919682631049348) (lf 954870335063883822) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 34638710399003) (lf 9371765731446508404766) (lf 34638710399003) (lf 34638710399003)) (node (lf 680011) (lf 122607492284464) (lf 680011) (lf 680011))) (node (node (lf 1812045835) (lf 3244303) (lf 7010564478907416199204) (lf 1812045835)) (node (lf 95669055742090) (lf 8855301925681393827856) (lf 95669055742090) (lf 95669055742090)) (node (lf 105015642808479) (lf 1080958476085575724) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892455) (lf 6936606350433440595976) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3547567) (lf 93465736511530) (lf 1140973581)) (node (lf 131404458745999) (lf 105563719991326) (lf 131404458745999) (lf 131404458745999)) (node (lf 1646665) (lf 9298276011418640646208) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623227781164) (lf 8781289767206029213708) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1677893641) (lf 3408249) (lf 882803388063350834) (lf 1677893641)) (node (lf 64325524299797) (lf 131953610063926) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092016033906830) (lf 950352989795991572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 1071933684510982156) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11074117765) (lf 2089087) (lf 801722104780570644) (lf 11074117765)) (node (lf 819750800968704134) (lf 1135039060579942512) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 68723839311931) (lf 6641611585233067819048) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 122607492333618) (lf 1728667) (lf 1728667))) (node (node (lf 42334217674757) (lf 3227941) (lf 936852087592419364) (lf 42334217674757)) (node (lf 33538393350181) (lf 109961363914776) (lf 33538393350181) (lf 33538393350181)) (node (lf 4362592313) (lf 7084369475098456277038) (lf 4362592313) (lf 4362592313)) (node (lf 1908841) (lf 6936714436824497684488) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237388) (lf 3408207) (lf 846770195682263082) (lf 114358941237388)) (node (lf 62125695672361) (lf 113260972589096) (lf 62125695672361) (lf 62125695672361)) (node (lf 128107132035209) (lf 1004396184519131144) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192090799) (lf 738667308461096972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3959644171) (lf 878307490117713936) (lf 1044938474622779448) (lf 3959644171)) (node (lf 846776247694688404) (lf 138551351017536) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823225868432) (lf 1004400584444756004) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905641205973) (lf 8781388847497343172622) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208417415) (lf 1040497) (lf 1098959680724369428) (lf 11208417415)) (node (lf 31339370061861) (lf 116557896908816) (lf 31339370061861) (lf 31339370061861)) (node (lf 1135012671898681516) (lf 9150449844055423057960) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942183) (lf 134155384815672) (lf 942183) (lf 942183))) (node (node (lf 918828891648401546) (lf 3457327) (lf 91263223595046) (lf 918828891648401546)) (node (lf 95119165653132) (lf 774702702684110872) (lf 95119165653132) (lf 95119165653132)) (node (lf 12953567420) (lf 9372062977818008420398) (lf 12953567420) (lf 12953567420)) (node (lf 132506789388457) (lf 1044909887320358920) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801155093) (lf 3359067) (lf 1098976173398310960) (lf 46732801155093)) (node (lf 32439284424723) (lf 136350985551916) (lf 32439284424723) (lf 32439284424723)) (node (lf 8634004080183119200394) (lf 1004393985764278284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762365821102) (lf 6567806579146423091212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 253977) (lf 12885450816) (lf 936853188714676284) (lf 253977)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1004396186532397094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 8781451897892126474254) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905708437736) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 1135014319085289502) (lf 130855843250284) (lf 99517413531813)) (node (lf 31339638497305) (lf 8855211861385427648542) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826967) (lf 1004407181917274154) (lf 1826967) (lf 1826967))) (node (node (lf 92919001391241) (lf 3211529) (lf 9002776810074652622884) (lf 92919001391241)) (node (lf 32438747504683) (lf 7527046280379342618640) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216705567) (lf 810742494819418156) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 1099000917779185732) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3227961) (lf 846767996659007526) (lf 96217938911371)) (node (lf 61026049777679) (lf 9298077831044803428376) (lf 61026049777679) (lf 61026049777679)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943787) (lf 1044949471886901256) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691241495) (lf 3342701) (lf 127557308317744) (lf 3691241495)) (node (lf 33538661834773) (lf 113261777895476) (lf 33538661834773) (lf 33538661834773)) (node (lf 1504245711217672206) (lf 122605076348942) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16175136976) (lf 114358604988428) (lf 16175136976) (lf 16175136976)))) (node (node (node (lf 4630585349) (lf 8389566525) (lf 81367618945044) (lf 4630585349)) (node (lf 56628540137479) (lf 954870335466537012) (lf 56628540137479) (lf 56628540137479)) (node (lf 67624059232307) (lf 7822284265248361283614) (lf 67624059232307) (lf 67624059232307)) (node (lf 1558312546783019034) (lf 122608163455024) (lf 1558312546783019034) (lf 1558312546783019034))) (node (node (lf 9597722763) (lf 3227925) (lf 801730900873592868) (lf 9597722763)) (node (lf 128654538793098) (lf 8855355968876922372112) (lf 128654538793098) (lf 128654538793098)) (node (lf 864796144030826654) (lf 8855355984270085161004) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 6936615357632695353352) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473615) (lf 3260741) (lf 801734199408476202) (lf 3288473615)) (node (lf 1071961176664260750) (lf 116558836432926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1477220814650114056) (lf 9150666037728258162766) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856700463) (lf 666609713886167052) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330428896601853558792) (lf 3375485) (lf 846774593728774194) (lf 10330428896601853558792)) (node (lf 93091568025198314593337364) (lf 12885426234) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595529) (lf 122605479067668) (lf 132505178595529) (lf 132505178595529)) (node (lf 112434676557187077582389300) (lf 6567707501054132387854) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 13221798021) (lf 140204578824383) (lf 882786895388934164) (lf 13221798021)) (node (lf 1035927981531652230) (lf 83572547584016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35738221977645) (lf 7822203205952626606120) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956932425629850) (lf 1004410480989077554) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9887797121270128132100) (lf 3162407) (lf 9002857874867945439268) (lf 9887797121270128132100)) (node (lf 59927477755949) (lf 131951596797976) (lf 59927477755949) (lf 59927477755949)) (node (lf 35738222010417) (lf 864786790262194222) (lf 35738222010417) (lf 35738222010417)) (node (lf 108807751488355205487820840) (lf 6936723444023752441864) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422724115) (lf 3539279) (lf 882798992701292586) (lf 3422724115)) (node (lf 62126769446953) (lf 138549740404776) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560226109437932765320) (lf 1004406080123928584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735759) (lf 8781388846397831544844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302559) (lf 878296495538143256) (lf 104460852903992) (lf 1302559)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 1004406082002976804) (lf 1728707) (lf 1728707)) (node (lf 139104664461493) (lf 747675610717143054) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 40134926016521) (lf 1024065) (lf 747687701855387684) (lf 40134926016521)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564735) (lf 9371873823335123632168) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1044957721713770556) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3260721) (lf 1044926379994775590) (lf 25840603766799)) (node (lf 26941189349415) (lf 9150359763266782461976) (lf 26941189349415) (lf 26941189349415)) (node (lf 565315) (lf 9297978767246163886132) (lf 565315) (lf 565315)) (node (lf 136905372803273) (lf 846751500763332616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981059645284720644) (lf 3318163) (lf 127550328602672) (lf 10182981059645284720644)) (node (lf 92487031301390908245950482) (lf 100067235512366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1495237412451287052) (lf 1004400582834143244) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856946281) (lf 7231889365801174908940) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 204817) (lf 13826023502) (lf 882808888305942588) (lf 204817)) (node (lf 1107989974220161174) (lf 136355548954736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002017000365523092) (lf 1004406082137194534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 7010609502809062080526) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1597573) (lf 136905574121688) (lf 9002749779680795328532) (lf 1597573)) (node (lf 125906229469349) (lf 878297596391964716) (lf 125906229469349) (lf 125906229469349)) (node (lf 66524816023577) (lf 783713200473751582) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 122609506533418) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 6198790635083801870468) (lf 3326217) (lf 855774093315014692) (lf 6198790635083801870468)) (node (lf 90067113590792198824411146) (lf 8855220860888101011472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823216607263) (lf 7600869300864496861228) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 127558314983528) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 3440955) (lf 1098992669428711462) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 9372026936926361485336) (lf 96218744414351) (lf 96218744414351)) (node (lf 8412670172895966150788) (lf 954868679756480570) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727060930637) (lf 5460875833932270125068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282175639) (lf 3342703) (lf 127550597431344) (lf 12282175639)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 1004406080526581774) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 7231970430594467725324) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483200005) (lf 139105067245757) (lf 114359141793812) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 131954482479162) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 94902964506261946789871642) (lf 9371873817837565493278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056413) (lf 122608700391472) (lf 2056413) (lf 2056413))) (node (node (lf 10403045515) (lf 3408159) (lf 855774093315080228) (lf 10403045515)) (node (lf 26941055131661) (lf 86871619387416) (lf 26941055131661) (lf 26941055131661)) (node (lf 9371810785588483047582) (lf 6715425586424339398702) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577798375) (lf 666607515399782408) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473609) (lf 3408201) (lf 855777391849963562) (lf 3288473609)) (node (lf 26941189365777) (lf 139648580960286) (lf 26941189365777) (lf 26941189365777)) (node (lf 128107132035271) (lf 9372081028500401651824) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438094895) (lf 7010429357724455305228) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 3383707) (lf 1098992670234017842) (lf 972861642219094152)) (node (lf 134702859460787) (lf 16912449594) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912724066449) (lf 122605479493652) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104933028083) (lf 6272631653468280750094) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2617319431) (lf 1148555359906676926) (lf 7231970434992514236436) (lf 2617319431)) (node (lf 22542605918217) (lf 92368640737296) (lf 22542605918217) (lf 22542605918217)) (node (lf 11658630518499585720364) (lf 8855247895680004816936) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 138553297895628) (lf 116011227922488) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 112711552835723) (lf 3309863) (lf 1098992669294493732) (lf 112711552835723)) (node (lf 59926403915789) (lf 6346391613663047041048) (lf 59926403915789) (lf 59926403915789)) (node (lf 532541) (lf 9298023799943902789678) (lf 532541) (lf 532541)) (node (lf 108807751488355205353373736) (lf 765686707202113544) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403094675) (lf 3473749) (lf 1098971775352274986) (lf 10403094675)) (node (lf 91882494649641645491191848) (lf 100067101294636) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5302231115) (lf 1044957718224109576) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485231) (lf 747674507715854348) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 105014032031887) (lf 13087522846) (lf 127557308317752) (lf 105014032031887)) (node (lf 65424633258023) (lf 136353133035596) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 122609506484260) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618382004) (lf 801718802353356814) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 79791760605869319544422404) (lf 925761) (lf 936839992964333604) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 9150296708473952649232) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823350956091) (lf 9372026945722454507560) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 1099000917242314812) (lf 1925351) (lf 1925351))) (node (node (lf 43433863536647) (lf 3227955) (lf 801731996895559718) (lf 43433863536647)) (node (lf 34637904994343) (lf 6715425574329711493144) (lf 34637904994343) (lf 34637904994343)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 74774038904840) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 99516071190661) (lf 3309923) (lf 855787287454646320) (lf 99516071190661)) (node (lf 133602810945683) (lf 112161863598126) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912724033677) (lf 950363984375562252) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 76969572433932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 303139) (lf 16643981347) (lf 1044938474891575356) (lf 303139)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (node (lf 974871) (lf 1044957720237375526) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 846754802519474190) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 90117) (lf 8121131065) (lf 1071934784022609934) (lf 90117)) (node (lf 29140078370853) (lf 17046683715) (lf 1044939574403203134) (lf 29140078370853)) (node (lf 66524816023607) (lf 7084306415907579953182) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 122606955397162) (lf 2023641) (lf 2023641))) (node (node (lf 92919001325703) (lf 3285391) (lf 765702099828031524) (lf 92919001325703)) (node (lf 128104447385737) (lf 7527028265980833103888) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956079) (lf 6715398563727063498796) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 122608298065982) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431691) (lf 3522869) (lf 114360349818918) (lf 113809185431691)) (node (lf 61026184060943) (lf 7084369463003828371480) (lf 61026184060943) (lf 61026184060943)) (node (lf 97926681115941660810297348) (lf 864791188308705334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150666052578913616040) (lf 8560136001704948105224) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954846693886673028) (lf 3309929) (lf 1071960072789655600) (lf 954846693886673028)) (node (lf 133053122240658) (lf 138550143057966) (lf 133053122240658) (lf 133053122240658)) (node (lf 936861435992506508) (lf 1071979316256817164) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161841) (lf 1071933684510490636) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1597579) (lf 17114833147) (lf 765693303735009300) (lf 1597579)) (node (lf 1026919682631073957) (lf 1080971124496269356) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 94300641436780481642561560) (lf 7084369466302363254814) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14564270233) (lf 1071979318270083114) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793767399556) (lf 3293453) (lf 1098968476816900132) (lf 7379454317793767399556)) (node (lf 129204361732267) (lf 7527082309176361648144) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691307167) (lf 7822239236948668891180) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443547845) (lf 1099009165928333422) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574514024582) (lf 3277117) (lf 855777391849898026) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 98966650126366) (lf 105015105872015) (lf 105015105872015)) (node (lf 15503843527) (lf 9150666030031676768320) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623630630956) (lf 639588116658765836) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282159239) (lf 3228021) (lf 1099009158747635760) (lf 12282159239)) (node (lf 64325255864357) (lf 112162400469046) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 122605076840462) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 855760902262603788) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074084997) (lf 139104999932092) (lf 801722101290909716) (lf 11074084997)) (node (lf 127005875314855) (lf 1080976073842098252) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 134154579509296) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3277089) (lf 1098968476816965668) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 100065759117336) (lf 33538124898317) (lf 33538124898317)) (node (lf 4362592317) (lf 8855247898978539700270) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 738665108900970504) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724123619464) (lf 3391821) (lf 1098971775351849002) (lf 79724123619464)) (node (lf 62126769446959) (lf 11274764328) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668906181) (lf 1004392885984198664) (lf 128107668906181) (lf 128107668906181)) (node (lf 110621361578709332299202606) (lf 6272631652368769122316) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269787) (lf 13087408144) (lf 855787287454646328) (lf 1269787)) (node (lf 134702859460773) (lf 116561118134336) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855378520966094717072) (lf 116009482977316) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028069) (lf 7010501416418004992014) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 13355786375) (lf 8523849793) (lf 1044916484659019796) (lf 13355786375)) (node (lf 31338833174537) (lf 9664151568) (lf 31338833174537) (lf 31338833174537)) (node (lf 139101174472877) (lf 1144006672785031208) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 14966161464) (lf 876645) (lf 876645))) (node (node (lf 774698310208405636) (lf 3260715) (lf 6936741474914936373286) (lf 774698310208405636)) (node (lf 103915460010125) (lf 9297915701458217795608) (lf 103915460010125) (lf 103915460010125)) (node (lf 12953567420) (lf 9150539919346505515054) (lf 12953567420) (lf 12953567420)) (node (lf 128108608430249) (lf 846751500763267080) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1220629) (lf 3424599) (lf 1044932977064558640) (lf 1220629)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 13758980235) (lf 1004384090159480844) (lf 13758980235) (lf 13758980235)) (node (lf 9372026984762366017742) (lf 8781397853597086302220) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 999903581552427150) (lf 13087719478) (lf 1099005860212703288) (lf 999903581552427150)) (node (lf 105015642841255) (lf 136353267253326) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206597) (lf 1098994318561935396) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 1098956382188994574) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 155655) (lf 136905775554793) (lf 6567779561946705330196) (lf 155655)) (node (lf 88255274378863047984037892) (lf 878301993499017246) (lf 1098986069003436100) (lf 88255274378863047984037892)) (node (lf 35737953542185) (lf 6715389548831227346974) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728663) (lf 122606955462698) (lf 1728663) (lf 1728663))) (node (node (lf 110510650499205) (lf 3514795) (lf 7010528450110397169700) (lf 110510650499205)) (node (lf 127554691580040) (lf 6641602564839673528336) (lf 127554691580040) (lf 127554691580040)) (node (lf 69823216705591) (lf 8855220876281263800364) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 1044957722250641476) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938927759) (lf 3506487) (lf 7231970444888118886438) (lf 96217938927759)) (node (lf 34637770743823) (lf 9150449835259330035736) (lf 34637770743823) (lf 34637770743823)) (node (lf 117111478853765) (lf 7822284278442500816950) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 936853185225015304) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087250813060) (lf 3244397) (lf 1071961172301299760) (lf 954862087250813060)) (node (lf 31339638579221) (lf 105565196386356) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 1004393985898496014) (lf 1695823) (lf 1695823)) (node (lf 132507124957392) (lf 8781451896792614846476) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 872488965) (lf 17114816747) (lf 765693307761541140) (lf 872488965)) (node (lf 1368103) (lf 1080971124630487086) (lf 1368103) (lf 1368103)) (node (lf 67624193466427) (lf 864777994169171998) (lf 67624193466427) (lf 67624193466427)) (node (lf 679963) (lf 14160429104) (lf 679963) (lf 679963))) (node (node (lf 2885787659) (lf 3260687) (lf 7231925407792333471780) (lf 2885787659)) (node (lf 128654538801323) (lf 9150449830861283524624) (lf 128654538801323) (lf 128654538801323)) (node (lf 140200551833775) (lf 8855301941074556616748) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449944167) (lf 936825697433911304) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 3178821) (lf 1098971775351783466) (lf 26939175854093)) (node (lf 855780147877691534) (lf 109961766567966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 3449251) (lf 114361155125298) (lf 3825410069)) (node (lf 64324987297813) (lf 136351656640566) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 1004396185324437524) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528305913909) (lf 1098955282677858316) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13221601413) (lf 8523735103) (lf 9002812830075578630164) (lf 13221601413)) (node (lf 1035927981531660455) (lf 1144046259834699888) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 33539064504365) (lf 6715398561528040243240) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056395) (lf 855781791305809970) (lf 2056395) (lf 2056395))) (node (node (lf 9887652990688889487364) (lf 3260709) (lf 8560136017098110894116) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 112160387203096) (lf 26941055082509) (lf 26941055082509)) (node (lf 4362592305) (lf 7822239238048180518958) (lf 4362592305) (lf 4362592305)) (node (lf 66528037642313) (lf 8560027915313891016712) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114358941237384) (lf 3440975) (lf 8781496949281563050026) (lf 114358941237384)) (node (lf 35737416605713) (lf 116559507521576) (lf 35737416605713) (lf 35737416605713)) (node (lf 128107668906121) (lf 122604673695752) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735783) (lf 6936714439023520940044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579283) (lf 1080971122617221136) (lf 103361341259832) (lf 10671579283)) (node (lf 1098981675319459988) (lf 139650862661696) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728595) (lf 116009483042852) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 747675606690611214) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13356032135) (lf 1040449) (lf 6272640672762163413028) (lf 13356032135)) (node (lf 26940786647049) (lf 131951059927056) (lf 26940786647049) (lf 26940786647049)) (node (lf 138551351550132) (lf 9298023796645367906344) (lf 138551351550132) (lf 138551351550132)) (node (lf 843843) (lf 1004407183125233724) (lf 843843) (lf 843843))) (node (node (lf 918828891447050372) (lf 3178801) (lf 846767993437683750) (lf 918828891447050372)) (node (lf 103365704237196) (lf 7379472332187444281368) (lf 103365704237196) (lf 103365704237196)) (node (lf 1581246) (lf 9372080992216517935150) (lf 1581246) (lf 1581246)) (node (lf 136904835899593) (lf 6936777487219280986120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182836929063844724740) (lf 3391835) (lf 103358120001584) (lf 10182836929063844724740)) (node (lf 63225878470707) (lf 138550008840236) (lf 63225878470707) (lf 63225878470707)) (node (lf 1679437) (lf 950352989259120652) (lf 1679437) (lf 1679437)) (node (lf 9372026984762097385646) (lf 765688906225369100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 253969) (lf 13087801408) (lf 855787290541670460) (lf 253969)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 122606686961702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 9002812826777043746830) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1106053) (lf 136905708437720) (lf 936838892378947604) (lf 1106053)) (node (lf 95119098552453) (lf 878307491728326696) (lf 134154378182764) (lf 95119098552453)) (node (lf 66524279119913) (lf 9150359766565317345310) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023623) (lf 950367284923760682) (lf 2023623) (lf 2023623))) (node (node (lf 110511187435657) (lf 3227913) (lf 801730896981262372) (lf 110511187435657)) (node (lf 58827831877675) (lf 8855211853688846254096) (lf 58827831877675) (lf 58827831877675)) (node (lf 34638307647519) (lf 7084360466799689891884) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 127558315802728) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955787) (lf 3277113) (lf 8781496947082539794470) (lf 113810124955787)) (node (lf 61027123585039) (lf 9150539907251877609496) (lf 61027123585039) (lf 61027123585039)) (node (lf 7822338331541218279556) (lf 9371873831031705026614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846250155) (lf 114358336978952) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 3162479) (lf 13959528496) (lf 10268893331)) (node (lf 64325524299827) (lf 116560312827956) (lf 64325524299827) (lf 64325524299827)) (node (lf 1504262753983479822) (lf 116008006647822) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1990771) (lf 76973062160396) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409392645) (lf 8389500989) (lf 846758097833033748) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1080971125033140276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 33539064422427) (lf 9150449838557864919070) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827037) (lf 116011227922480) (lf 1827037) (lf 1827037))) (node (node (lf 10403029131) (lf 3277077) (lf 8781451909986754379812) (lf 10403029131)) (node (lf 1417261) (lf 9150666003643397701648) (lf 1417261) (lf 1417261)) (node (lf 1144019871287656622) (lf 7822347323339725979692) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7986798631) (lf 7010402333927667777544) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957193) (lf 3293509) (lf 8781451913285289263146) (lf 1140957193)) (node (lf 1071961176664227982) (lf 131951999451166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1477237857281687560) (lf 9150666041026793046100) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 61030076637231) (lf 6567707499954620760076) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84122774184073) (lf 3416479) (lf 9002857882564526833714) (lf 84122774184073)) (node (lf 93091568025198314593222676) (lf 14227767354) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858284177) (lf 1004407180440879124) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434528969722038816768052) (lf 666610813934665742) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 7231862348606289805445) (lf 140204310388927) (lf 114359141859348) (lf 7231862348606289805445)) (node (lf 1384489) (lf 8855121781696298680336) (lf 1384489) (lf 1384489)) (node (lf 68723839311925) (lf 9150368779262130241576) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832804045) (lf 122607492759602) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797121270329483268) (lf 3211559) (lf 855774096402137124) (lf 9887797121270329483268)) (node (lf 59926672416781) (lf 136349643374616) (lf 59926672416781) (lf 59926672416781)) (node (lf 4362575929) (lf 954858784151781422) (lf 4362575929) (lf 4362575929)) (node (lf 108807456308923179341512744) (lf 936839991085285384) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422740499) (lf 3375445) (lf 114360618680362) (lf 3422740499)) (node (lf 62125695639569) (lf 139649252048936) (lf 62125695639569) (lf 62125695639569)) (node (lf 8560262138234951729288) (lf 1004407179635572744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203907735727) (lf 9002749775282748817420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4228112399) (lf 878300893584719896) (lf 1071961172301299768) (lf 4228112399)) (node (lf 65424767508531) (lf 139651399532616) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990867) (lf 950363985986175012) (lf 1990867) (lf 1990867)) (node (lf 139104664330421) (lf 8781397854696597929998) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 40134926082057) (lf 991345) (lf 6936723459416915230756) (lf 40134926082057)) (node (lf 57727112224777) (lf 6198817656675055681552) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356244535) (lf 9150539916047970631720) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 116011094081596) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 3326257) (lf 91266713255974) (lf 43432789811215)) (node (lf 34637904994347) (lf 9297933715856727310360) (lf 34637904994347) (lf 34637904994347)) (node (lf 1614019) (lf 9371765743541136310324) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 855758700152291336) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516071190675) (lf 3514795) (lf 7248216112) (lf 99516071190675)) (node (lf 92487031319405306755432466) (lf 11677417518) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1495254455082893324) (lf 116007872430092) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584211053) (lf 765688909715030028) (lf 7584211053) (lf 7584211053))) (node (node (lf 532505) (lf 14228676692) (lf 8781532987974186729532) (lf 532505)) (node (lf 1107986125593821334) (lf 138554572243056) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974931) (lf 1004407181648838694) (lf 974931) (lf 974931)) (node (lf 17114783987) (lf 7231970431693979353102) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 747678905225494548) (lf 1138823)) (node (lf 99517413499013) (lf 810742495423397932) (lf 99517413499013) (lf 99517413499013)) (node (lf 66524279021593) (lf 7084333437505344225310) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368585) (lf 1044951123436044330) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379382255801213173892) (lf 3178765) (lf 114360215535652) (lf 7379382255801213173892)) (node (lf 90068884532267570048622626) (lf 9150368766067990708240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 96111964126363120197550110) (lf 7822230229749414133804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778560549) (lf 1071984269629177960) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 1071947978162143270) (lf 7600770206283894702214)) (node (lf 131403384971431) (lf 9372062965723380514840) (lf 131403384971431) (lf 131403384971431)) (node (lf 1630279) (lf 1116998268757737530) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 6051171644292049518604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671546515) (lf 3482023) (lf 1071984262045827120) (lf 10671546515)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405532717255) (lf 1004407180038225934) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 936852085981806604) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630683653) (lf 139104664395965) (lf 1044916484390125588) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080971125838446656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 94905178124558541550665770) (lf 9150666011339979096094) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810587) (lf 14966980656) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3440927) (lf 114360215601188) (lf 11476787339)) (node (lf 59926672416811) (lf 92369177608216) (lf 59926672416811) (lf 59926672416811)) (node (lf 1144019320927797406) (lf 810743594331045934) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 3424585) (lf 882798990016839722) (lf 79724190736521)) (node (lf 62125695688749) (lf 94569274638376) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912455614601) (lf 9372081032898448162936) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332567834702) (lf 666609717912698892) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 118757524684948) (lf 3408255) (lf 1044932977333436466) (lf 118757524684948)) (node (lf 99517816152213) (lf 17046683706) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579089) (lf 950350791846445092) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905641320661) (lf 738668407435853838) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617368583) (lf 1148553160883421374) (lf 846758101054357524) (lf 2617368583)) (node (lf 57727112241189) (lf 94567664025616) (lf 57727112241189) (lf 57727112241189)) (node (lf 95509714830349899919687724) (lf 9150395800859894513704) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1827023) (lf 122608297689144) (lf 1827023) (lf 1827023))) (node (node (lf 95117487743109) (lf 3326247) (lf 1071946878650515492) (lf 95117487743109)) (node (lf 59927477723149) (lf 7084306412609045069848) (lf 59927477723149) (lf 59927477723149)) (node (lf 4362543153) (lf 9371810776238875213870) (lf 4362543153) (lf 4362543153)) (node (lf 136905372803303) (lf 6936741458422261956616) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3490133) (lf 97860293378096) (lf 12013707411)) (node (lf 91882494582086001678942224) (lf 11543199788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7181295691) (lf 122604674187272) (lf 7181295691) (lf 7181295691)) (node (lf 131407411798191) (lf 6936723446222775697420) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 105014031999119) (lf 13087604776) (lf 13959528504) (lf 105014031999119)) (node (lf 93694038668630720082395158) (lf 138552156323916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531287650685304900) (lf 1044957720103157796) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9150688575524852891828) (lf 78069084061710) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 8560036937906308562980) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 9371657637358869921808) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356211759) (lf 9298275998224501112872) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 1004410481794383934) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3375413) (lf 8781451911086266007590) (lf 43433863667727)) (node (lf 26941189316623) (lf 7084360455804573614104) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734412161093) (lf 9150449850652492824628) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150666052579048063144) (lf 1098953083654176776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108257235077) (lf 3178857) (lf 882808885621522480) (lf 117108257235077)) (node (lf 100067639189650) (lf 113261375242286) (lf 100067639189650) (lf 100067639189650)) (node (lf 121510062301325) (lf 1004407179904008204) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210993) (lf 846753699786522636) (lf 7584210993) (lf 7584210993))) (node (node (lf 319523) (lf 16643981379) (lf 8781695117560772362300) (lf 319523)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (node (lf 1540295949250248726) (lf 122606687453222) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 16577781943) (lf 8781496933888400261134) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 155653) (lf 66528306077753) (lf 6125057704176870785044) (lf 155653)) (node (lf 29140078338053) (lf 17047249022) (lf 8781695118660283990078) (lf 29140078338053)) (node (lf 31339772715033) (lf 9371702681051725103134) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 950357389318963242) (lf 1777815) (lf 1777815))) (node (node (lf 110511187370119) (lf 3293443) (lf 6567806592340562624548) (lf 110511187370119)) (node (lf 92919873962120) (lf 9150341744470226436112) (lf 92919873962120) (lf 92919873962120)) (node (lf 69823350956063) (lf 783720897055146028) (lf 69823350956063) (lf 69823350956063)) (node (lf 1089999768121016514) (lf 1071979319612260414) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 87420906365063) (lf 3359031) (lf 1044926379994841126) (lf 87420906365063)) (node (lf 34637770743847) (lf 7527091320773662916632) (lf 34637770743847) (lf 34637770743847)) (node (lf 97926681115943859833552900) (lf 1116992771199549494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 846751503984590856) (lf 1925227) (lf 1925227))) (node (node (lf 954862087250813074) (lf 3342697) (lf 1098981670956531760) (lf 954862087250813074)) (node (lf 1482805) (lf 139649654702126) (lf 1482805) (lf 1482805)) (node (lf 990906280989769868) (lf 1098994316951322636) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192074449) (lf 1098955282677366796) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597587) (lf 16980599027) (lf 6567806583544469602324) (lf 1597587)) (node (lf 1026915284316102788) (lf 1135014320024813612) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 34638710399027) (lf 7600878300367170224158) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711884953) (lf 1098994318964588586) (lf 16711884953) (lf 16711884953))) (node (node (lf 1138699) (lf 3326221) (lf 801730897383931940) (lf 1138699)) (node (lf 129204227498123) (lf 8855247882485865283600) (lf 129204227498123) (lf 129204227498123)) (node (lf 140200686117039) (lf 8855256905078282829868) (lf 140200686117039) (lf 140200686117039)) (node (lf 16443547813) (lf 5239505895649074839560) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3277119) (lf 882798990016774186) (lf 1187857)) (node (lf 131404458746023) (lf 100066161770526) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893165191) (lf 9298239982621621616704) (lf 13893165191) (lf 13893165191)) (node (lf 110016382146554406048989228) (lf 6936615359831718608908) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6715326495144419672198) (lf 3277173) (lf 846774590507515954) (lf 6715326495144419672198)) (node (lf 64325255864341) (lf 113261912113206) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125297806) (lf 1071979316391034894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 64329148440629) (lf 8781505939988143390732) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221568645) (lf 1139548161054572732) (lf 7010564470111323176980) (lf 13221568645)) (node (lf 100617059360903) (lf 1135019269370642508) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738222026805) (lf 8855211866882985787432) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728715) (lf 134155384815664) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3178789) (lf 7010609514903689986084) (lf 1155085)) (node (lf 59927477723179) (lf 10201022488) (lf 59927477723179) (lf 59927477723179)) (node (lf 35738356228145) (lf 9297969756748374245422) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577781927) (lf 6567779555349635563528) (lf 16577781927) (lf 16577781927))) (node (node (lf 936828446616682632) (lf 3490125) (lf 7231970447087142141994) (lf 936828446616682632)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (node (lf 128106595131529) (lf 1004393985495842824) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 738667307924226060) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3959676955) (lf 810727101253836816) (lf 882808885621522488) (lf 3959676955)) (node (lf 134702859460757) (lf 131954281152576) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080978823360118928) (lf 122606552743972) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104933028053) (lf 8560027918612425900046) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 11208351879) (lf 1040505) (lf 8781695095570539806740) (lf 11208351879)) (node (lf 57728185999399) (lf 105562780467216) (lf 57728185999399) (lf 57728185999399)) (node (lf 139100905971885) (lf 7527136365566029725736) (lf 139100905971885) (lf 139100905971885)) (node (lf 942181) (lf 130856849883192) (lf 942181) (lf 942181))) (node (node (lf 918813498284261508) (lf 3309867) (lf 7010528451209908797478) (lf 918813498284261508)) (node (lf 846771849111306380) (lf 6420241640352802766872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12953567420) (lf 9371900848231422787630) (lf 12953567420) (lf 12953567420)) (node (lf 136905372803301) (lf 855758700152225800) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46730922074131) (lf 3473751) (lf 97863783039024) (lf 46730922074131)) (node (lf 32439284441139) (lf 116559775957036) (lf 32439284441139) (lf 32439284441139)) (node (lf 15772278987) (lf 950349690724188172) (lf 15772278987) (lf 15772278987)) (node (lf 9372026984762366017710) (lf 9002758782482003574796) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8191210140077751713934) (lf 1597498) (lf 130849266565176) (lf 8191210140077751713934)) (node (lf 135802505322675) (lf 138552290541646) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206549) (lf 1099000915631702052) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986896951) (lf 801718802756026382) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 155659) (lf 136905641238745) (lf 738671706507608084) (lf 155659)) (node (lf 88255274414891845003001860) (lf 878307491057238046) (lf 127557308350568) (lf 88255274414891845003001860)) (node (lf 35737953542169) (lf 774706001218994206) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827015) (lf 950362886877184042) (lf 1827015) (lf 1827015))) (node (node (lf 92919001325701) (lf 3522823) (lf 936842191987621924) (lf 92919001325701)) (node (lf 127554691563656) (lf 6715389541134645952528) (lf 127554691563656) (lf 127554691563656)) (node (lf 34638576082975) (lf 9150368781461153497132) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 122608700719172) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 3178809) (lf 936852087726637094) (lf 113810124972175)) (node (lf 61026049810447) (lf 9371810764144247308312) (lf 61026049810447) (lf 61026049810447)) (node (lf 125907571875973) (lf 8855301946572114755638) (lf 125907571875973) (lf 125907571875973)) (node (lf 16846282987) (lf 8781505937789120135176) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3260781) (lf 1044942872669356080) (lf 1237015)) (node (lf 64325255864371) (lf 109963242962996) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028197556239) (lf 950352989393338382) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175186128) (lf 9002812825677532119052) (lf 16175186128) (lf 16175186128)))) (node (node (node (lf 1409359877) (lf 2072701) (lf 9002776801278559600660) (lf 1409359877)) (node (lf 30239724216359) (lf 1135014320159031342) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064487979) (lf 1116979577060016158) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 14965735472) (lf 1007691) (lf 1007691))) (node (node (lf 5033271307) (lf 3178773) (lf 936846590034198564) (lf 5033271307)) (node (lf 1053937981860438154) (lf 9298023783451228373008) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 140200551833759) (lf 7822320301741961707564) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047274535) (lf 6272532570977943535624) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973577) (lf 3195205) (lf 801734195918815274) (lf 1140973577)) (node (lf 1071961176664260774) (lf 112160789856286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 57729259970569) (lf 9372081002112122585152) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 6124985642184786214924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 3187075) (lf 97863783088178) (lf 31337759285257)) (node (lf 93089501971846011145191444) (lf 138550679928886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178595533) (lf 116008409235476) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727329169461) (lf 6051198666989325418510) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074183301) (lf 69826975227967) (lf 846758097833099284) (lf 11074183301)) (node (lf 1035923583082487942) (lf 1135043458626453624) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 68723570860085) (lf 783718698031890472) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 950363986925699122) (lf 1663131) (lf 1663131))) (node (node (lf 9887797105876965343236) (lf 3309861) (lf 846766897147379748) (lf 9887797105876965343236)) (node (lf 59926672416805) (lf 113259898847256) (lf 59926672416805) (lf 59926672416805)) (node (lf 4362592305) (lf 9150404811357684154414) (lf 4362592305) (lf 4362592305)) (node (lf 66528037642281) (lf 747672308155727880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114358941221000) (lf 3457359) (lf 7231979454286396899370) (lf 114358941221000)) (node (lf 62126769446957) (lf 131952670539816) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262142083443769540) (lf 122604673761288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192058063) (lf 7010501415318493364236) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671579275) (lf 13087473688) (lf 1071960072789655608) (lf 10671579275)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 122606552809508) (lf 696403) (lf 696403)) (node (lf 136905641074869) (lf 747675607227482126) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1122313) (lf 1024121) (lf 747687701318516772) (lf 1122313)) (node (lf 57727649128485) (lf 136349106503696) (lf 57727649128485) (lf 57727649128485)) (node (lf 138551351550124) (lf 9371810772940340330536) (lf 138551351550124) (lf 138551351550124)) (node (lf 942187) (lf 116012436914236) (lf 942187) (lf 942187))) (node (node (lf 918828891648401540) (lf 3211569) (lf 882796790993518630) (lf 918828891648401540)) (node (lf 103365704188044) (lf 7600833261072361553944) (lf 103365704188044) (lf 103365704188044)) (node (lf 1581244) (lf 7084369478396991160372) (lf 1581244) (lf 1581244)) (node (lf 136904835899561) (lf 936846588155150344) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 104457765847088) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 139649520484396) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59928551661581) (lf 1004396184787566604) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372022478413690945710) (lf 6936741460621285212172) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 532511) (lf 13423370312) (lf 8781505966376422457404) (lf 532511)) (node (lf 855784546461073558) (lf 138552693194836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406036) (lf 116009617260582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114800375) (lf 846754799298215950) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1138821) (lf 1121531563521933528) (lf 738671709997269012) (lf 1138821)) (node (lf 125905692598437) (lf 1080971124227833896) (lf 1071984262045859944) (lf 125905692598437)) (node (lf 66524279119897) (lf 6641611579735509680158) (lf 66524279119897) (lf 66524279119897)) (node (lf 1630359) (lf 1004410480452206634) (lf 1630359) (lf 1630359))) (node (node (lf 110512261177481) (lf 3260681) (lf 90163711967268) (lf 110512261177481)) (node (lf 58827831894059) (lf 6641611572038928285712) (lf 58827831894059) (lf 58827831894059)) (node (lf 69823216672815) (lf 7379508371979579588652) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 14966980716) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 3359035) (lf 855775195913764902) (lf 96217938911367)) (node (lf 91277957943849737030778894) (lf 9150666008041444212760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8412634141899923931268) (lf 9150666024534118629430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772246187) (lf 1071971069651173384) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 3244399) (lf 130855843250224) (lf 10671562903)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504262753983447054) (lf 122605076414478) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7852679219) (lf 1071933684510556172) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2483134469) (lf 68727329366077) (lf 855765297221992468) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 1116999922052169780) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 67624059232299) (lf 9371810767442782191646) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810643) (lf 122608297689136) (lf 1810643) (lf 1810643))) (node (node (lf 11476770955) (lf 3408153) (lf 9002812838871671652388) (lf 11476770955)) (node (lf 26941055131685) (lf 9298239956233342550032) (lf 26941055131685) (lf 26941055131685)) (node (lf 1144019871287656606) (lf 8855392013067104190508) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6912794663) (lf 936826796945555464) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 3342661) (lf 9002812842170206535722) (lf 26939175837705)) (node (lf 26941189365801) (lf 136350046027806) (lf 26941189365801) (lf 26941189365801)) (node (lf 1477237857281671176) (lf 9298276037806919712880) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 69826438291535) (lf 666609714423037964) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119307280490633) (lf 3441021) (lf 8781505960878864318514) (lf 119307280490633)) (node (lf 103915996995749) (lf 16107044922) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595473) (lf 1004410478975811604) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434676543674628493180980) (lf 8559955861018387841038) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1105927) (lf 1148555360443678942) (lf 81371108671508) (lf 1105927)) (node (lf 26940786663461) (lf 9371630615761105649680) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723839311917) (lf 9371729708147047514152) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353237) (lf 1098994319501459506) (lf 16980353237) (lf 16980353237))) (node (node (lf 95117487743115) (lf 3227943) (lf 8781505953182282924068) (lf 95117487743115)) (node (lf 33538124849165) (lf 138548666662936) (lf 33538124849165) (lf 33538124849165)) (node (lf 4362575921) (lf 1116988373153038382) (lf 4362575921) (lf 4362575921)) (node (lf 108807751456828358694338600) (lf 8560036922513145774088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422773267) (lf 3391829) (lf 1098992669697146922) (lf 3422773267)) (node (lf 62126769446929) (lf 95669054717996) (lf 62126769446929) (lf 62126769446929)) (node (lf 8560262142083443769480) (lf 116012436488200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507191861423) (lf 747674507178983436) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10551816850382935736334) (lf 878301993096364056) (lf 1098982770468175928) (lf 10551816850382935736334)) (node (lf 34638441930791) (lf 116561923440716) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 1004407181514620964) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513108) (lf 765690005200125966) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 79790579942186610048679940) (lf 8121098305) (lf 7010510435711887654948) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 6641539514444890226704) (lf 31339370061833) (lf 31339370061833)) (node (lf 35738356244527) (lf 9150666016837537234984) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 122608163848252) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 3162419) (lf 1071947978161651750) (lf 43433863553039)) (node (lf 26941189349391) (lf 6715398552731947221016) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630403) (lf 918833285130829876) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 114358336552968) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235091) (lf 3162467) (lf 130849266139184) (lf 117108257235091)) (node (lf 100617462112403) (lf 105564793733166) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912724082829) (lf 122604942196748) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946225) (lf 9002776796880513089548) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 532497) (lf 16107044899) (lf 114361826639932) (lf 532497)) (node (lf 1107989974220062870) (lf 139654083887216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974919) (lf 1004410480183771174) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 936852086116024334) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204359) (lf 8523849851) (lf 747678905762365460) (lf 1204359)) (node (lf 125906229502117) (lf 900827139401121836) (lf 125906229502117) (lf 125906229502117)) (node (lf 94298575369917379513745432) (lf 8855220868584682405918) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16711885013) (lf 116009886122026) (lf 16711885013) (lf 16711885013))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 1044925280483147812) (lf 7379454313395251101828)) (node (lf 90068884478223274941366282) (lf 9371729694952907980816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691372719) (lf 8855247897879028072492) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443580645) (lf 130856849883244) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600842263877932630150) (lf 3178813) (lf 801734195516145706) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 92369580261406) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302198343) (lf 1144019866924613690) (lf 5302198343) (lf 5302198343)) (node (lf 62129722466349) (lf 6124958620587021942796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282159251) (lf 3424627) (lf 1099005860212703280) (lf 12282159251)) (node (lf 33538930286613) (lf 12214288438) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532717199) (lf 1004410478573158414) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 8560136003903971360780) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630814725) (lf 139105000128732) (lf 81371108605972) (lf 4630814725)) (node (lf 100617059377319) (lf 1116999922857476160) (lf 100617059377319) (lf 100617059377319)) (node (lf 94905178124558541550665754) (lf 9298239963929923944478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827027) (lf 127558314950704) (lf 1827027) (lf 1827027))) (node (node (lf 13624270987) (lf 3473695) (lf 1044925280483213348) (lf 13624270987)) (node (lf 33538124898341) (lf 94568200896536) (lf 33538124898341) (lf 33538124898341)) (node (lf 1581121) (lf 7084360467899201519662) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 936830095480487944) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 3457353) (lf 114360618254378) (lf 114908697059469)) (node (lf 35737416622121) (lf 95668786282536) (lf 35737416622121) (lf 35737416622121)) (node (lf 128106595147913) (lf 14965956656) (lf 128106595147913) (lf 128106595147913)) (node (lf 110621361578709332567834670) (lf 8781316788803793485836) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 972861642219094152) (lf 3441023) (lf 8781695112063214223410) (lf 972861642219094152)) (node (lf 134702322573477) (lf 109964048269376) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178546321) (lf 1004393987374891044) (lf 132505178546321) (lf 132505178546321)) (node (lf 136905641320629) (lf 6567779558648170446862) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 79187223900077411688054791) (lf 9408965512754617893054) (lf 855765300309114900) (lf 79187223900077411688054791)) (node (lf 31339370061863) (lf 95667175669776) (lf 31339370061863) (lf 31339370061863)) (node (lf 11658900736126696718380) (lf 819747495050919976) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 2089183) (lf 127557509644344) (lf 2089183) (lf 2089183))) (node (node (lf 112709673787525) (lf 3162411) (lf 1098968476817391652) (lf 112709673787525)) (node (lf 103915460059301) (lf 7527028270378879615000) (lf 103915460059301) (lf 103915460059301)) (node (lf 4362543153) (lf 8855337970971087274030) (lf 4362543153) (lf 4362543153)) (node (lf 132506789404841) (lf 7010528434717234380808) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013723795) (lf 3539285) (lf 846774590507466800) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 105564659515436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5302214667) (lf 1071979315988381704) (lf 5302214667) (lf 5302214667)) (node (lf 140203773452495) (lf 7010510422517748121612) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999886538786652302) (lf 13087637548) (lf 134154378182712) (lf 999886538786652302)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 116009483468836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9298262528114529304756) (lf 846754799298150414) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 747687705345048612) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 6715371526736136437776) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356211743) (lf 9372062974519473537064) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 122609506697278) (lf 1892547) (lf 1892547))) (node (node (lf 81604190059559036492267526) (lf 3391797) (lf 846767993437749286) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 7379508360984463310872) (lf 61026184060967) (lf 61026184060967)) (node (lf 55530505183301) (lf 9298059832039456702516) (lf 55530505183301) (lf 55530505183301)) (node (lf 8855486620552901755048) (lf 7010609499510527197192) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117110136316053) (lf 3211625) (lf 114361826246704) (lf 117110136316053)) (node (lf 133053122248883) (lf 116559910174766) (lf 133053122248883) (lf 133053122248883)) (node (lf 121509793800333) (lf 1004410478438940684) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194665) (lf 855760899175481356) (lf 7584194665) (lf 7584194665))) (node (node (lf 352291) (lf 16644595832) (lf 1071960072790048828) (lf 352291)) (node (lf 66524279136309) (lf 6420223629252828135454) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777875) (lf 1071979318001647654) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 9002857862773317533710) (lf 9372063017957968363702) (lf 9372063017957968363702)))))) (node (node (node (node (node (lf 286725) (lf 8121032761) (lf 6272631656766815633428) (lf 286725)) (node (lf 88253503491431971867082756) (lf 878296495940796446) (lf 1071961172301676606) (lf 88253503491431971867082756)) (node (lf 66524279136297) (lf 6420241643651337650206) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728711) (lf 93464058855466) (lf 1728711) (lf 1728711))) (node (node (lf 84122371432581) (lf 3318163) (lf 765702100364902436) (lf 84122371432581)) (node (lf 127554691580068) (lf 9371702673355143708688) (lf 127554691580068) (lf 127554691580068)) (node (lf 34638576148527) (lf 7084333445201925619756) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1099000917376532542) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387271) (lf 3408183) (lf 91266713321510) (lf 96216999387271)) (node (lf 25841409253391) (lf 9150404799263056248856) (lf 25841409253391) (lf 25841409253391)) (node (lf 117111747322053) (lf 1144014369366425654) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 8781496930589865377800) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 3178861) (lf 1044939574134423600) (lf 7822230218758660702340)) (node (lf 33538930286643) (lf 100067638165556) (lf 33538930286643) (lf 33538930286643)) (node (lf 990904631520952460) (lf 1099000914021089292) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124957392) (lf 801717703244398604) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 873778601320824964) (lf 16980599019) (lf 765693304271880212) (lf 873778601320824964)) (node (lf 1026919682362613892) (lf 107214061125678) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 34638710399019) (lf 9150404802561591132190) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117012018828214424) (lf 1099000916034355242) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 1006739467) (lf 3162383) (lf 6936777502612443775012) (lf 1006739467)) (node (lf 129204361715851) (lf 7527136352371890192400) (lf 129204361715851) (lf 129204361715851)) (node (lf 140200686117023) (lf 954857684640153644) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 630578717843881992) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3350935) (lf 114360618188842) (lf 9346855575561)) (node (lf 131403384938639) (lf 10603675678) (lf 131403384938639) (lf 131403384938639)) (node (lf 8486430125394151096454) (lf 9372026958916594040896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824868412175078228012) (lf 7010402336126691033100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1253401) (lf 3252619) (lf 855781789896474674) (lf 1253401)) (node (lf 64325524299813) (lf 116560447045686) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092566125265038) (lf 1004392886789505044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 1098992667683880972) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10000375941) (lf 139104597278908) (lf 936846588960456724) (lf 10000375941)) (node (lf 127005875364007) (lf 1080980471888609364) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738222026797) (lf 9150359772062875484200) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056403) (lf 116010422566962) (lf 2056403) (lf 2056403))) (node (node (lf 42334217707533) (lf 3195173) (lf 7231970443788607258660) (lf 42334217707533)) (node (lf 59926403964941) (lf 105563317338136) (lf 59926403964941) (lf 59926403964941)) (node (lf 4362592313) (lf 819750793585803310) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 738665109437841416) (lf 15503777959) (lf 15503777959))) (node (node (lf 936828446616682632) (lf 3359055) (lf 8560136020396645777450) (lf 936828446616682632)) (node (lf 26941055115281) (lf 112161460944936) (lf 26941055115281) (lf 26941055115281)) (node (lf 128107668971721) (lf 950352988990685192) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192090831) (lf 6567779557548658819084) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3959644179) (lf 878301992559493136) (lf 114361826246712) (lf 3959644179)) (node (lf 134702322458773) (lf 136352327729216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080978823360086160) (lf 950357388916310052) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 139104933028021) (lf 738668411462385678) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 13355835527) (lf 8523817025) (lf 1071938082557493268) (lf 13355835527)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 105565801316524) (lf 8855301938875533361192) (lf 105565801316524) (lf 105565801316524)) (node (lf 876647) (lf 134154579509304) (lf 876647) (lf 876647))) (node (node (lf 7527046280383705464964) (lf 3326251) (lf 8781415882289246978086) (lf 7527046280383705464964)) (node (lf 103365704237220) (lf 6715389545532692463640) (lf 103365704237220) (lf 103365704237220)) (node (lf 12953567420) (lf 9298276001523035996206) (lf 12953567420) (lf 12953567420)) (node (lf 132506789388489) (lf 114358336487432) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46730922074117) (lf 3490135) (lf 1071954575231434800) (lf 46730922074117)) (node (lf 32439150206995) (lf 131952938975276) (lf 32439150206995) (lf 32439150206995)) (node (lf 13893197963) (lf 1004392886252634124) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 765688905688498188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080579601) (lf 12885426211) (lf 134148204101688) (lf 2080579601)) (node (lf 135801968418983) (lf 139651802185806) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 950352991003951142) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 801718806245687310) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 548875) (lf 1121531563521933528) (lf 7010501419716539875348) (lf 548875)) (node (lf 88255274414894044026257412) (lf 1116999920575774750) (lf 1071984268622545000) (lf 88255274414894044026257412)) (node (lf 66524816023605) (lf 7822194193255813709854) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023647) (lf 950363986388828202) (lf 2023647) (lf 2023647))) (node (node (lf 110511187370117) (lf 3178761) (lf 765702103854563364) (lf 110511187370117)) (node (lf 1400875) (lf 7084324422609508073488) (lf 1400875) (lf 1400875)) (node (lf 69823216705583) (lf 6715425585324827770924) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 1071979320014913604) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198713999) (lf 3211577) (lf 8560136018197622521894) (lf 113811198713999)) (node (lf 61027123585063) (lf 8855355973274968883224) (lf 61027123585063) (lf 61027123585063)) (node (lf 125908377182341) (lf 9150449851752004452406) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943819) (lf 936856483759947784) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691192343) (lf 3309933) (lf 107759387836464) (lf 3691192343)) (node (lf 33538661834789) (lf 112162266251316) (lf 33538661834789) (lf 33538661834789)) (node (lf 1504262753983479878) (lf 1004396184921784334) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 132507124957392) (lf 846753699786588172) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 2483101701) (lf 8389566573) (lf 801722100888240148) (lf 2483101701)) (node (lf 56628540203047) (lf 1144021519413788718) (lf 56628540203047) (lf 56628540203047)) (node (lf 33539064487963) (lf 1144001175226892318) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007643) (lf 116011093688368) (lf 1007643) (lf 1007643))) (node (node (lf 2885804043) (lf 3195157) (lf 8560090981101837107236) (lf 2885804043)) (node (lf 128654404575370) (lf 9371810759746200797200) (lf 128654404575370) (lf 128654404575370)) (node (lf 140200551768223) (lf 7822338316140471222316) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449927751) (lf 639585917098639368) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854089) (lf 3227973) (lf 936846590436851754) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 113260301500446) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1477237857281687620) (lf 9150666036628746534988) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 69826572574767) (lf 6272559594774731063308) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410057) (lf 3219847) (lf 1098976173398360114) (lf 3825410057)) (node (lf 93091568025198314593337380) (lf 139650191573046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858316945) (lf 122605479002132) (lf 114912858316945) (lf 114912858316945)) (node (lf 64328208916533) (lf 666610813397794830) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13221666949) (lf 14093884496544902529086) (lf 855765297222058004) (lf 13221666949)) (node (lf 1035927981128999046) (lf 1144052856904466556) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 68723570860077) (lf 7084333443002902364200) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056347) (lf 1004407182454145074) (lf 2056347) (lf 2056347))) (node (node (lf 81000834017446539126980612) (lf 3326245) (lf 8781496945983028166692) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 116558433779736) (lf 33538393350157) (lf 33538393350157)) (node (lf 532543) (lf 9371765740242601426990) (lf 532543) (lf 532543)) (node (lf 66527500509225) (lf 747672308692598792) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1204243) (lf 3490127) (lf 8560145027595900534826) (lf 1204243)) (node (lf 35737416572945) (lf 136350717116456) (lf 35737416572945) (lf 35737416572945)) (node (lf 7969930299079227113608) (lf 950362884595482632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192058031) (lf 738667311950757900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86871821664394) (lf 878288798956634136) (lf 1098981670956531768) (lf 86871821664394)) (node (lf 34638441930803) (lf 136352864600136) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 950362886474530852) (lf 1745107) (lf 1745107)) (node (lf 139104664461525) (lf 6936723447322287325198) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 40133315338247) (lf 1024113) (lf 6567788577942053109796) (lf 40133315338247)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 138551150149804) (lf 9298086847040151207976) (lf 138551150149804) (lf 138551150149804)) (node (lf 106994141370981130044981282) (lf 122609506680892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3244337) (lf 114360349753382) (lf 1171471)) (node (lf 1433647) (lf 8855211858086892765208) (lf 1433647) (lf 1433647)) (node (lf 1597507) (lf 9150404814656219037748) (lf 1597507) (lf 1597507)) (node (lf 128108474212521) (lf 9002812823478508863496) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182981059645083369476) (lf 3490139) (lf 13959102512) (lf 10182981059645083369476)) (node (lf 92487031319406406334308386) (lf 98967723868206) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1495254455082893380) (lf 122604942131212) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1974385) (lf 7010528436916257636364) (lf 1974385) (lf 1974385))) (node (node (lf 4362280977) (lf 13691805772) (lf 8560172059089269456956) (lf 4362280977)) (node (lf 1107989974220161190) (lf 139652204838996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9002984002601856041108) (lf 122606687027238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 1071934784022183950) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1204357) (lf 136905708339416) (lf 8781388850795878055956) (lf 1204357)) (node (lf 99517145063557) (lf 1144021519011135528) (lf 1099005860212736104) (lf 99517145063557)) (node (lf 66524816023593) (lf 6715398556030482104350) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 116012436766762) (lf 2023575) (lf 2023575))) (node (node (lf 110512261243017) (lf 3293449) (lf 846766893926055972) (lf 110512261243017)) (node (lf 58827831861259) (lf 7527055287578597376016) (lf 58827831861259) (lf 58827831861259)) (node (lf 69823216672799) (lf 7527082324569524437036) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 130856850686062) (lf 7852564549) (lf 7852564549))) (node (node (lf 113811198828687) (lf 3391803) (lf 1044949473900167206) (lf 113811198828687)) (node (lf 105015105904807) (lf 9298239960631389061144) (lf 105015105904807) (lf 105015105904807)) (node (lf 8412670170696942895236) (lf 9372062982216054931510) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126030764498567338) (lf 1098992667415445512) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10268893319) (lf 3285391) (lf 134154378182704) (lf 10268893319)) (node (lf 64324987412517) (lf 136351522422836) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 950362884998135822) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395719213236274) (lf 1098955282677432332) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4630618117) (lf 14020088513050675347516) (lf 882786895388868628) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 878307492667850806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576115755) (lf 8855337962174994251806) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 116011630624816) (lf 1810635) (lf 1810635))) (node (node (lf 13624254603) (lf 3490073) (lf 846766893926121508) (lf 13624254603)) (node (lf 33538393350187) (lf 9372026932528314974224) (lf 33538393350187) (lf 33538393350187)) (node (lf 1144019871287591070) (lf 9150666019036560490540) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473613) (lf 3375433) (lf 846770192461004842) (lf 3288473613)) (node (lf 35737416622125) (lf 138549069316126) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147973) (lf 9372063014101892137072) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029808201775) (lf 6936642381429482881036) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 84122707067016) (lf 3506557) (lf 9002893911361545863218) (lf 84122707067016)) (node (lf 103915996995733) (lf 16643981370) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579145) (lf 116008409726996) (lf 132505178579145) (lf 132505178579145)) (node (lf 112434676557187076642734132) (lf 6125057700878335901710) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1006706695) (lf 1148555360443547838) (lf 1098959680723943444) (lf 1006706695)) (node (lf 31338833174565) (lf 86871082516496) (lf 31338833174565) (lf 31338833174565)) (node (lf 68723570810925) (lf 7379508369780556333096) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 122608163455032) (lf 16980353229) (lf 16980353229))) (node (node (lf 112709673787531) (lf 3260711) (lf 9002866882067200196644) (lf 112709673787531)) (node (lf 59927477723173) (lf 139648178307096) (lf 59927477723173) (lf 59927477723173)) (node (lf 4362575921) (lf 1144009971319914542) (lf 4362575921) (lf 4362575921)) (node (lf 108807751488355205487591464) (lf 765686706665242632) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10134659219) (lf 3424597) (lf 9003056036550084984874) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 98967589650476) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8560262142083443753096) (lf 122609506254856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773485263) (lf 6567788564747913576460) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 105014032031895) (lf 1080971123154092056) (lf 114362363183160) (lf 105014032031895)) (node (lf 34638307680295) (lf 131955086458956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1004410480049553444) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 6936741461720796839950) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 79791760605864921497911300) (lf 991297) (lf 7231871364596804927524) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 6715326490739862650896) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356244511) (lf 9298239969427482083368) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 1071979319478042684) (lf 1876163) (lf 1876163))) (node (node (lf 43433863536651) (lf 3195187) (lf 1098969576328527910) (lf 43433863536651)) (node (lf 61026184060971) (lf 7084333434206809341976) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 136904835670185) (lf 1044909887320424456) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136283283) (lf 3195235) (lf 134148203675696) (lf 117110136283283)) (node (lf 133602945179827) (lf 109962840309806) (lf 133602945179827) (lf 133602945179827)) (node (lf 112713566560397) (lf 1004406080392364044) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211049) (lf 801717702841729036) (lf 7584211049) (lf 7584211049))) (node (node (lf 1297071879068254224) (lf 16107724912) (lf 1071971073140834364) (lf 1297071879068254224)) (node (lf 35737953558581) (lf 138555109113976) (lf 35737953558581) (lf 35737953558581)) (node (lf 581655) (lf 122609506500646) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 8560136005003482988558) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1597575) (lf 8389615675) (lf 747678909252026388) (lf 1597575)) (node (lf 125905692565637) (lf 918841537910636588) (lf 125905692565637) (lf 125905692565637)) (node (lf 94300641436780481776877608) (lf 9371729702649489375262) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 14564368537) (lf 122606955888682) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 90167201628196) (lf 7379454317793297612932)) (node (lf 90068884532266470469812234) (lf 6715425569931664982032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691372703) (lf 7379517379178834346028) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241477) (lf 134154579509356) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842271574581174410) (lf 3195197) (lf 93462246850602) (lf 7600842271574581174410)) (node (lf 131404458746027) (lf 94568603549726) (lf 131404458746027) (lf 131404458746027)) (node (lf 13893181639) (lf 1117024657037197370) (lf 13893181639) (lf 13893181639)) (node (lf 68726792233005) (lf 639588116121894924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546503) (lf 3178869) (lf 130849266565168) (lf 10671546503)) (node (lf 64325524332597) (lf 105565330604086) (lf 64325524332597) (lf 64325524332597)) (node (lf 131405532684431) (lf 122609506304014) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 846753703007846412) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 9463472261) (lf 139105000128700) (lf 1071938082557001748) (lf 9463472261)) (node (lf 96218610196615) (lf 1135014321366990912) (lf 96218610196615) (lf 96218610196615)) (node (lf 94905178124558541550600218) (lf 9298275992726942973982) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827019) (lf 14966161456) (lf 1827019) (lf 1827019))) (node (node (lf 11476885643) (lf 3490079) (lf 90167201693732) (lf 11476885643)) (node (lf 24741897609229) (lf 95667712540696) (lf 24741897609229) (lf 24741897609229)) (node (lf 35738356260921) (lf 7527082325669036064814) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577847527) (lf 666607518889443336) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059465) (lf 3539273) (lf 93465736577066) (lf 114908697059465)) (node (lf 26941189333009) (lf 98967321215016) (lf 26941189333009) (lf 26941189333009)) (node (lf 128107132035269) (lf 1004379691844468744) (lf 128107132035269) (lf 128107132035269)) (node (lf 110620845065368920025317422) (lf 9002677717688710758412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757524684936) (lf 3473791) (lf 1071954575231909938) (lf 118757524684936)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080978823360118984) (lf 950352990869733412) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 139104664576213) (lf 738668407972724750) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9597689991) (lf 8523849849) (lf 8781505944386189901844) (lf 9597689991)) (node (lf 26940786663433) (lf 98965710602256) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557138605) (lf 7084369471799921393704) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826975) (lf 127558314950712) (lf 1826975) (lf 1826975))) (node (node (lf 112711552868493) (lf 3195179) (lf 765703199339659302) (lf 112711552868493)) (node (lf 95119232770189) (lf 7822176175558769311768) (lf 95119232770189) (lf 95119232770189)) (node (lf 532537) (lf 8855364992568851546158) (lf 532537) (lf 532537)) (node (lf 136904835915977) (lf 936842190108573704) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013756563) (lf 3359063) (lf 855781789896425520) (lf 12013756563)) (node (lf 91882494649641645491159056) (lf 109962706092076) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13893214411) (lf 1004380791624548364) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452463) (lf 8560036924712169029644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552459926) (lf 13087653934) (lf 127550597431352) (lf 999903581552459926)) (node (lf 93696104730989123407855638) (lf 116562057658446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531287650685304852) (lf 122606553235492) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9298276040562678857908) (lf 855761998687109134) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 84122371432583) (lf 3227907) (lf 8781397866791225835556) (lf 84122371432583)) (node (lf 128104447402149) (lf 7084306408210998558736) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823350956087) (lf 9372080988917983051816) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 1044957721847988286) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 3424565) (lf 855775192826708006) (lf 87420906365067)) (node (lf 34637904994319) (lf 9150395792063801491480) (lf 34637904994319) (lf 34637904994319)) (node (lf 55531042054213) (lf 9150503893848021368884) (lf 55531042054213) (lf 55531042054213)) (node (lf 9150634525732254580904) (lf 7231970428395444469768) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117110136283269) (lf 3228009) (lf 1044938474622779440) (lf 117110136283269)) (node (lf 1089971177462849682) (lf 131953073193006) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 990906280989769924) (lf 1044957718492545036) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722695729) (lf 882782497342357516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 417827) (lf 16913031292) (lf 1098981670956924988) (lf 417827)) (node (lf 35737953558569) (lf 6715371534432717832222) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 1099000915765919782) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 8781505941087655018510) (lf 2039929) (lf 2039929)))))))
set_option maxRecDepth 524288 in
private def p37945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aac954429f870a0a7c77a92d31dda495c78b83a5252d0a7e77a8f13053e3bb41c283931e2e0e9493a8ebc8727264476f82b3053e3bb41c98f0105c63aac055870904a649641c28ee70f360df495c829d11ba21ec47592b725390a7e77a838d1e2e0e2c75e92590566264414f8edf085a3c041718eab01563c4c3848ef5086e3c2c109821504a60e147738d551aae4b3c958827f1e221a243bf8725130e262443d887d11ba25f414e82ef05ea0bdc75a8f1500ca1b0c91683e907d64b1496687db102e18940c552cd9e223b9c3c886830cfe3c4c3bf8765094213744038d210dae160c2948516a5633b7c3848703053a237443d88eb2539264616e8f0107264b347764889911226421c9d2b102b60e4a958c38525614b0e96c8358a4bb26b44685259870a07f40ff8edf1dda3bd492c82dd1e020e741cf8ebd24ba3c5a92cc1ff1dda0e1492c92979d7a01340ad92c2931f221c954898f1e2d0a7e1c28ee7252e0a7c159822125a3012478992ab85a63aaa1c9d2ab1d790a7e1c2929725963c3c78988871e2e4ab4954898f1dbe0e4c113802900923aac055856d24aa49ec14f4393a52e221c78b92a9131e3b7c9568f130d220e149658f0f1dce19d43508f110efe4b4475582e31e020e4c1d488351dda3af4918921d130e4ae443d88dd25454b46055856d249a0a7a965c0510d4e089a954c8871e2e0e14110804d25523af2956c8871e2e3c4c1c28ee70e0a1c1c3848f151dbe263c93482211e1e005402482ad1d56160c1908a918ada2a424c7c2dd255d221e78983850d4a088c1138029009201440268eab1e1e3af445188870e124ab2451d2db1e25221e78986930ada1c944c788871146034405592ada55a3b7a94bcee704a64a5c77692d11dea0e1c1c5838d25964b4c7808ebd1e2e3b7c159821305c64a8c7558f1311ba237c384887b10fa23ac4c388d3259e4b6c1ac872507ee198434482351e2209fc76952db8f023b9a96cc8ef046a4b5e44088d4996308a43538f0f1e263b9c75585830ada32c454852d5809208a2968d2971dda4b441598ef525a70e141c5838d1d7a4b2478b52d1a52e3bb41c28ee7259a3b7c381827f1dea3c441c3838b071a3c0475e8f17009a1a9411482e31d563c4c05586890efe1c2414f88dd10f6261c39292cf8ad615b49208f0ea59b4b2c77a48c3932e230a965c385070e0e2c1c68f011d7a3c5c16e92c9809a4b1e3528228a58b17842f386190aa2019e27a80670b3e1b0429352c384524b0633a8380a55f4abc78052bf8e120a6a95ec4d506b14aee2818f0ea5470acc95152b99dbe4ae47735297a52e3af41c29274a5731c0c17983e31e1549d60ad837b009a49d295bc27f07c63c44785877f256b13141ac52b1a4b64ac2959c8d1135a23aa958cf17255f0e7c77a5297a52e3b7c92c92ad85ba3c04955c39d1de949661c29258a5530e9477a52a791d60d6a952c6a50f3608a400b837ea53f1e6c3eb5297a52e4a7c77a52a385364a863848f12a53f0854159828f04a60e14773839d074a3c0478b82e30f363aac78980ab0e120a7c46e887b11d625ec4c3929d04fe3c44344877f0e461c94416856b0ada1f5c78787ff250614a436b529d84a63b9c381929b8f024a6626e8358a52f3bd41d28f17070a495a94ac9af11bd4a4e33c82aca523109c21b8eed076a3c021b6c15106d94a3e15687111e294a3605582c308b20a64945d27b12394a2647a9287935a2432942c3b524954a0e27980510d4e1452940c5d70bb23c3c93fc4f300a21a9c28b527d8c3a17ba93cceab24f23c3a93dc9ad11b949e678985830ada0b6c5b0527791a626bc47b527583120604939c1990c3e06fa938c00b06e1162600d82ac8b07162431b8582a4df25c4451526d913e49ae4d3892ea4d301443538224a4cf0f4477a52659316498e4d388c8a4c31a5401c820ea4bf1c5406082aea4bb056c92dc79b0701496677a838b074a3bb478b92578d4a1e6c1c08017045132c605d86c9045219cc1568f1306421dfc3c58cb0a4ab226c068525385f60bf4928ceb51e2a02ec927c7110559493639288dd135a261a925c37b06fa005c33a8228a49309fc1e18f111e2e1de434586ab0da12a467558eb5028e04ac548412183fa016c1838236823f047c00d81209dcb1e6c1de87da9daf0a2c14286a10df13ace06086509d5b3b5c7568edd05ea3aca756c2ff05e63ab276bcee51d5e0c2c76b493d933624f2381ced31dce0bc476f47018e0619c438045438636491a29bc5430a6e1862923c7110ecd38de71c8e370c3135e66bc8d7b0c31491633f82b0a48748bc0f28557839a009a2a8c5570c021542920c4f30bce1a8c28c523f8e1e1c34328523d8c4606f24e0c623037d1b664d989548daf1b6433086d6929f073406145718ab215c2445c9c10b1e222c4a7523b8abe15fa91ccecd1dc20994774476b8e220ac23b4c76b0cf21da291bc7f9096d48d631281be83831c5432841b7838218140db5233817e0aba918c7090e4548be0cd81cb03c948b61938250a4571a7437c522986ca0f7a67dc18f02d206c253cccfb03da07d453c4cfb986607ac5554b07960e48a468783fb19f52c1e5858b0707ee2bfa914c40d080233ba913cebd03563bd2912cf151e261dd47735223816602dc32852218ce6487e0268228a43b056c1bf521b83f2082a90cc04701c9) (ReplayFast.packedGroup 6 0x1ca632585848a3323e44d388e0883720fc31c884687273aac0558ee700660db609b80ca853f13cc28c416d80d61862067c393259601442798ee7019e3c04268836d1e2e3c4c41a829f18821a440b68eab043e1ca42b585192506175c30d841b07763bb43ca87b513462204490845c8837175c78b88350d22355475e85ed0066195422e8b511242220445889a302e2106c3db47299dce033c78084d106da3c5c7898835053e3104348821f08ba248449188811106268c4c687270e5219b465f43939dce033c78084d106da3c5c7898835053e3104348816d1d56087c78784f1006e15b41c98ebd009a089c1dd8eed0f2a24c42808529134a220c4c687290ede1dfc9128f11188f1adc37e49a59e260db478b8ee7019e3c042688835043e311a498c36d1e2e033c7808f13106a1a4410f8ee7125e24c44408883131626943948cbf8f621dbc3bf92250ffe3c4464bc6b70df5313e4cb89a4872715b401b84f1106a1a442ec845d0a0a49ac490429f82da033c780926924f105b677380cf1e0213441b68f17043e01241c982df1dbe0a7c78981fd106a3104113816d1d7a0eec776842d25464a2c22d416d9dce033c78084d100920e4c1b68f171e2620d4620869105be3b7c384821f02da175c2ec8f0f09e614642b58727131a220c623c92308b905b677380cf1e021344024839306da3c5c789883518821a4416f8edf0e1207f414f821f188e09dc12e8f111da6313c3918987131621ec44088dd1162268c14e87b70006003420d816c989f1af41b68f17019e3c0478988350d221c240fe821f0ede489437d87ff0f6e267c43d88dd25460a7421380af1e163ad4192929c988f0db478b80cf1e023c4c41a86910e1207f4024821f1dce310c3b7877f244a3c4435b86fb0ffe1edc4cf89a1134621ec43e888111ba23b44c5829d06ae1c9c0528125188b15ac0724c438e460d64946898898833c4c10f8ee70d420874788877f04ee1e4462c43939dce08943508f111e261dfc13b87911889033e1b68f171dce35541c983c11d7a3bd4067804905c6089493486a11e1e3c442ec8277100a310c93e8c46819f0e4c77a83b51dda0f0475e836d1e2e087c7558033019e49a478784f10d2e176448f85050ada3c4a551c015055d263e36183250499247e0a8879503fe24ac498887b110623d445989a506ab0d541b840cf87260f0475e8033076a3bb40a8836d1e2e1e540ff8ef5043e0b7410d821d08be3b7c14f8f130e1202ac348829d11ba238443d8881113622b44c3899f11f20dcc1b8929107a23c2c76980cf0ad615b478784f30a32175c1aac7b3081205b2067cf131dce1c94067922506aa0d4c1928c4e87270db478b821f1dce4b2c787869707261a847888f130efe228c75585830ada325c16e8edf053e221a451c04905c60882443c70903fa02ac2b6888687270db478b92cb1e1e1a5c2788223044e0b741718029009a3b7c14f8eab1e263af40fe80ab0e1215b42ec829d0a0a23744d6892a86db1a941c9836d1e020f0c16e822286db0e4c4c782df11463aac92c8aa31882087c77383c7077a3af477a8eed006613440ff815108b2247448f892110f621f444088f511da22c41b68359080a05aa620ceab1e26087c9658f0f0b0615b467a4aa38726263c16f8eab1e261a9410f8ee7188232fc96582271e1e160c00b856d24b63bb42128f0b063a3ad40a3812b154532fe7558ee7077a3bd477684d1084a3c2c18e83171d6a051c769812b04ba0f4453e849d14fd310692c8393131e228c16f8ee7252e02ec3b582b11e2a19e494e8ed303f61ac465f83bd1dea3bb4268825d18824b0a65fceab1e26087c9658f0f0b0615b465f529d80ca093294bceab043e3b9c75a81470256029c54a83c71d7a3bd401984d101960d7444e928d935e23b292cc3931dce0bbc92a8ed31aae093400d80650ed63ad41818f14a4ab0bbc77382fd05f63c5475a924d81761daa6abc2ef1dce19e436182b11e2a02ec1818eb498830f341e88ed315230924125801b0cf20ac24c7c3930d4a087c7739269044608941e383bd002a00a40248ebd1dea3bb4268898f1d563c3c773842505523c2c18e8f130b062a424c7c1ff02a2116448e892110f6220447a88b106da05ac2028c4087271a9410f8ee71dbe07f414f8393044608941de83c300923bd47768f011d561344216928c87270a7c76f81fd0d4a087c7738f1311461c244c78f0105d60e4c02492a3044e237447083c7077a21ec4408ebd1dea3bb4475898711f20544268835d06da0dcc1ac8125079a0f4433282771da61c94788856b0d7a039400d824e931f3b7c789870911460a7c0fe83c305c64b2c7558f0f015615b43498887a49a0a721c9cedf0d4a110c21682eb1dda01241de8226853f3b7c773870305ea0a7c0328eb4853f3b7c77382ef0e060bdc12686c31e29087e14f83930566087c4438f16843f0e1414f821f044e013475e80491d5600a400b839305664b2c787925907320ea47768f0106f60b7495c8edf1e264ab4055856d053a49ec92a421f87261a9478b821f1d560b8c957421f87260acc14f898f1dbe3b9c3508f111e261dfc3528f17255a087c3438671070a4b2c78784f124b200dc055856d0e4a261c4c5887b11022374497829d0a0a0bbc38185d70bb2093475e8991803a06221c9c29f070a3b9c11080491e26)) (q (ReplayFast.packedGroup 6 0x4dc1ab4a8d819e08441bd498d9dea033c05289110e063b4c76f81fd000e094c10f898d1dda0f447898709053a237c470887d1102234c47c8235046619a4938498d931a2a340678211014a008448887031da63b7c0fe800704a63c4c384829d11be21f44698235079a0dea546c0cf131a0844052802112221c0c76f81fd000e199c14e88dd10f62434773837b24ea0f3426d80cf04a6087c544d2270839271633f8764931b2444381898c93430dc493b8232931b001c5aa4911819e094c10f8ee71dea24444e28219131a13442628f011e1620fc1e183b51d7a3c5c77681510f2a07fc4d08ed324aa0f441b888f710fa234c11a82330d62016c78a8eb5063e49324d0cef51dce26342628f0b1222001c067827f062e0aa415580b501761c4475581471d6a48943c5812b1525263648880071dce263478589a11da60c5c54680b501763aac0a38eb502562a241818f15151f1c441554a8d931a3c2c4d08ed3062e2a524d0c98d1e1627144888ef5000e033c1298ee7151a0f4477683b5077a3c0492a8f1713420aa4157831f0e0a3c4c9128691106a310a4d0cef5151a0f447769255079a07ec4888007019e094c7738021016a02ec1c18eab1d6a19fc09582ab06ae4acc4d04a8d931a3c2c48880071dce310405a80bb1d56051c75a812b05f62a24547849d151931060fd898d1e163bd400380cf04a63b9c54a82ef063e0c7475a89a111a221ec4758aa5a44a0d6254ac911055126364888ef5019e094c7738a9510f623445528ed303f60be41ea898d046a08cc358805b24a12a966208cab154a02d405d8cb0954b244400380cf1dce33d46528c8b047a2a9267ac0cf04fe3c447738cc38efe3c4a645cc8b047a3292655c0cf04fe3c446208471138a244477a80071dce0f3c77683b51e261dfc2728caa997f19e41284cb19d56033c13f8f111222001c7738eb5028e0bfc0958a8915260c6c3bc8f1498832a5443d88d112223bd400380cf04a63b9c62080b501763aac0a38eb502560bfc544898d1da609fc18d878e98832a5443d88d1188224441574c419dea033c1298ee70e223c543c5830104fe3b4c0fd83d50d6208d2552c301251d2a564758a95000e033c1298ee7016a02ec7558eb505fe04ac1ab4a9591d6001c06782531dce2a543888f15244a2a861808358952b23ac06789c5042e244400382531dce0ab4177835906ae4894092832101c63ad40958eaa938b24444e28a950d4208a40248a8b06420c74785922515412a2e7558007043e3b9c75a814702562a2a550c0cf152a09fc76989c505de3bd400382531dce13146aa4a95938a244400380cf043e3b9c788828b063629d678a8779188127164888007019e087c65f8ed304fe3c444e282ad0e22489462049c59222001c65849119dea001c0678253043e3b9c16e82df04223c0475584d1138a2a9400d80bb1d6a33d40a3812b1da62a54550827f05fe355c7888f0b0f0609441b083cd093e23bc53a8881122207a420e4aa5938a3b9c16f8eab1e26033c108821f24923b4c13f8f110efe330c75a814702562a943b5878a99873b9c78980cf24923b4c13f8f110efe087c16f8211138a3bd416e8f0109a201943b58f150f16330c67c83011e16496433c8251093e494a92cc9c50561494e0a68118a493271406782110ed649221b7c1fb07a20dba924cee7043e3c5491282fd0f1a330a4e2cee71dea0b7478084d1000e033c12982ef138a0c8418c831d244a3b4c7858d5586b24acc4c649c585de3b9c77a82dd1e02134416f8eab019e08440038253043e3ad40a3812b138a0d5c475887b11a22684769827f063648943c58aa493430bbc4c6805b1e16268411b4cb1802a02d46584cf5997e0b7c755821f1dce3ad40a3812b05f62a52490c9a7124132fe003821f1dce494c6404c418f1632724d2d2831e1d001e77380071e260aec76f867305660b4c75589a3816a0aba003cee7000e3c041688f1293431ac418f8f14931b0bbc0fd83d5046a08cc358805b1e2a0c8475a43558ef21b42003c2b31dce20fc75e8355000a001c014803304523aac78982bb1dbe0f0c78b83b51dda1e5477a80cf04a6087c77380b501c603ac092856b1e260abc38287111e2a489415482ef131a26841af88eb10f623d41b883cf07a23c2c18b8ed286ab0acc41f8ebd1dce3c4c16982bb1d563b7c02480b50452038c075812506a91ed6389865086ab15ac1da8eed02a20f0c78b879503fe3c4c3488ef5016a033c129821f1dce0d5415787050e223c5491282a905de26344d0835f11d623b4477887b10fa220447a898912fe0dc439083d10f4e1ed24d0c79503fe1a4425e846d105a1c843d8898708061a1a4c6c3c31e2e0ed4776879503fe3bd40678253043e3b9c4cf89a110f621f447a88ed12fa0dc41af83d108061ed69248ed286ab15ac3ca8f130d2202d40678253043e3b9c15787050e22489415482ef06aa0d7c25e846d105a1ed439089a3115f269c4c5435582a21e540ff88eb11da21ec43e88f5115e26841aa49318162211e0988eb4907f01341e082288d0f21ec47a8370819f3b9c06782b30d0e4b441124687819e0acc9348f0f09e2087c77386870d4a3c4c78b82d305760b447558edf1e02012445180b507820ed475e8eed1dea03ac2ec803b0ad6247c28247b7935a23d222cc4c1084e1162067c0cf1de9) (q (ReplayFast.packedGroup 6 0x1c0c0f3823511a221ec486841f0ffe001c47583590ede234c43e88df12560a2c3508a1b190208a419680290092014402686b71d563c3c75e8ed7015614a414e866324ae140c2ec8f168243033c14586a11dea24443818007043e3b9c11881210726134478083b5190208a4194804915150e4e11881e712221c0c7698edf000e033c129821f08b23c0414b83bd1e2e3c4c3848835110221ec48e845c852f211c64941218462079c0678ef5024224443818ed31dbe001c129821f1dce3c543858297110221ec44d88eb06ae049444e83931925227678a8ee712221c0c77a80cf04620a5c00382531dbe3b4c0f3870b110221ec4758357024a226c10f8121108e0e4e10b83bb1d7a038c1c9488183fa234446e823700120a72423cc81093a492a22cc3b5250a320424e8c92852f1374773423183ce3bd448887031da63b7c0fe8007019e094c77382311e2a1c2c14b823700120a7446e887b11d6136c48880cf0e06001c1298aa51dcd0a5e4888edf1e2a1c2c0fe8007019e094c77388d111a621ec43e88eb11be0a740558eab05c63c0491284d106b108c606781e705163bd448887031da63b7c0fe800704a61adc11883cd046a2344469887b10fa23ac46f82971d6a02bc5494297879a033c10889110e06001c129821f1dce0ca422c84db197a00741ac84a107021dbc4e2423192221c0c76f81fd04624a8c42382971341211e48887031dbe07f41188c40853326bc44e42319dea244438188dd10f623ac067800704a63b9c94d8f1283cf3bd448887031da63b7c0fe8ee70cce19ac3588f1503ce0a641e683d104620f547768f0b13422374470887b110223ac43f884709a23c041718a8d1d56053c0ad80ab002200cc75e49a1819e08444888edf03fa001c10f829d015602bc1be8eab1d6a1e6c17183291e2e3c04789883508363312423cef51da60a641ea8f0b07a23bb41e680cf03ce08443588f150d5204844888703000e094c10f8ee706b20d5c3b78125108e0ca465e837b003a046425387650cfe0df214cc0cf03ce3b4c77a89110e063b7c0fe800704a63b9c14c8009015608cc75588d105c621ec7808f1311d613444c6c78106b124c633f83808533033c0f3821104263b4c3588f150d5219ac33386611dea048448887031dbe07f40038253043e3b9c658829d1dda237446f887b10fa23ac486892b11a608cc000805500b63ad422c8f0b098a0a641ac841f083a3af43b787ff034e056c0c38ed7004e175c29484f32575116609089110e06001c0678253043e3b9c1948cb909b60d5c65e8125093e046214cc16312221c0c76f81fd019e094c0038667053a237443d890d1dea087c77384c51511079e76986b11e2a1aa433586670cc2033c14586a11dea24443818edf03fa001c129821f1dce079c014804900a2013410b8eab15163c3c75e8c8101560ca4658829d1e163bb446e84c507aa21ec475890d12560d6420f876f0ffe3b5c29485030bae17647728f1683cf19a4067828b0d4224443818ed31dbe07f4129821f04520a640f38f01076a20fc7768ebd1962054400489a083cf0a64067828b0d4208a476986b11e2a199c77a89110e063b7c0fe800704a6087c77384d108b20a6c14e9291001202bc78582331d6a0ca44688c87190621ec24f88eb121a301c1ab81e7083911667738ef509a20a64067828b0d4208a476989110e063b7c0fe8253043e237446f887b10fa2434469841d046600246588eed0776489a14cc9110e063bd4067828b0d42199c76986b11e2a08a41e88eed076a3c0477384d107aa3c2c76f81fd000e0a6443d88dd053a02bc75a832909da321a14ccef5019e0a2c35082291da60f4477683b51e020ef478b891d19f104866558eed1262263400a89110e063b4c00380cf04a63b9c77a828b0d4208a41da83bd1e023c5c268829911ba21ec475891d130e0d5c0928d55024219843588f1508b23ad40958eab01da15ac78988350e4d33e677384d1000e087c418845c88b3244476f8007043e3b9c19484591e1504866558eed002a24c4067828b0d4208a4488800704a60a6446e887b11360eec75e8cf91da6048476f4d55802a24c4067828b0d4208a414c88dd10f6226c6558eed07763af467c89111da63b7c00382530cce04860908eb501620e4a14cccf9131a029448887031da63b7c0fe8007019e094c14c829d2522199c3858f0b02423c541948eb499f3029448887031dbe07f40038cf89957029448887031dbe07f40038cab19f3234c43e88df152532ae0528cb112221c0c6554cb192221c0c7698edf03fa001c0678253043e199c334829d11be238443e88811dea234c47c8cf89263029448887031da63b7c0fe80cf04a6087c4988eed1916237c470887d1102234c47c8cb10cd23bd467cc3d124e208ca658c9110e0602944988eed1916237c43e88d319573b4c76f81fd019e094c93382349917244476f81fd1883001c549d2a1053924c605289110e063b4c76f81fd000e033c1298a9312623c4c175870901620a7475a8a9591c24b5c0904931819e094c48887031dbe07f400380a50cce0a7446e887b11d63b9c5498f011dea13441ab893105d52a4e067898d014a008448887031da63b7c0fe800704a63b9c1718eab1e261c2414e88dd11be21ec43e88eb11a62a341e6823504663bd4358805b1e2a3ad41948f0b098a) (ReplayFast.packedGroup 6 0x11c0c0802101d549262e988290f4149062e785eca45b141c2f452278b9e17a2912c15b06f5028e32e84af0ea6216a050c0a10026028a67ac6e519e93c5e3ac875f0d093c563de87cb0d093c463f6865d0f721f0c4118f109e271a743ee4f1190aa3c3e3a2874b0d093c2e31281ba9deb0fec1ef4eed8cbe127c0d081de9dcf18946624edf839a03fc0ee4ed78c421bc440b4ed38cae210a75ec6f10f1d3ad61b283b09d5714d44aac9551aaf26cc49c4d558c4a35524abc9ab12ad22d64aa89b3116935560ca81ba99f31adc42a4cf58fda197436d868510561d1442a4cc5833206ea661c7b90f861a1245fc973117d32f63f68cb98f9a32c630e8812995707340ef420b807a082a649c6530a0e17aa646c31b249d1b1e36386c50c31322e3888764990f1fe442b4c418d16200436840cf8d8e033a552c67f02be0e02549c679151b01841264a8b808e03aa45bc973116d2a2605a80e294eb011c50dd22301c5269634e86fa93431a7c29b86fe933f02d417082ae886f07e421b82c1257d235646a884b134e265439e498186ae24ae94688c690fb0f54358887c92431af449540ed817e1942074c0e9002a03b2464c921119125fe3108618926718940de45898d861c442c482509257019412848d183f2243448989ad132e2344465823504661984000820c92471a8c3eb47b190061ec248ec70b061a02bc14e48df80b60c1c0fc88df046e19843338209108e237246fc1f911a2234c4d689af118a237c104866311b924464cb8922921f056c1df925a91ef07e434788070412107c47ac8c7135e243a46ec0af060e0a72441c6210dee205243ec1f904ae0c3c11a487b89e215b42824847a4f6231240cc97112651ece92e88c48e4f2c8c381c1e915811a1e3848726852f1dc414b45218a42009a336c6790cfe094400e83828a07006c01082510cf60e0a1d3c1f90d320e9c10442978e0e1c8a118c0a70256032a10fc69d0df9048602785e70311033e035824e801f013c92040079dce033c129800712223b7c0fe812104fe3bd4788800f043e0a5c78084d104623c2c213866d254508c677380cf02423bd414b8f0109a2087c007821104fe3c444888edf000e094c78987090efe1a246218359106a23ac78b887b11ba08c477683e308b31e6c1be4393864a094214bc21f019e003c090827f1e223bd44888edf03fa001c1298ee705c63c4c75587090efe02ac14e88dd10f623ac94c421f801e033c090827f1e223bd44888edf000e094c10f8459079a4ae41c98eed052e140c21682951e020b8c7898eab0d121a1c20f890f122621f4441898913021c9436b856b0ada14a44d24687819e048413f8f11100e3bd2281c0cf001e084410f8b88852f3b9c26d8ef4801f244476f92a1019e048413f8f11001e1aac78a86871e020a5c2818703077a211c78546878d0e0e4c4d04687801e19a433080cf024209fc7888ef512223b7c0fe8253043e0ed41e083c31dda3af478b8151100a1a1c22c83cd07260dc447a887b12f6267c3d986d68d0f033c0908ef504fe3c441e18f17100a0ed4776800f0d563c5400386871e160c9464688119022180c40c4687819e3bd44888edf03fa001c129821f1dce131494883cf0536107c94388dc801f244476f8ee711ee3c043438f0b05e624741da800f1dd9247606781211dea3b9c3438f0b12223b7c1798007043e320411e8c8f079e492c776468791ee3c04090891d1dda25fc1c98459079a26844888edf03fa087c1e083c31d7a3c5c0a887950d0e24aa4d0c121019e09fc003821f0f2232724bfc12111ee3c0448e8eed019e09fc7888007043e3b9c0078c81064a29d2007c0cf024209fc78889111dbe07f400383c107863af478b87950d1624ac43d88dd12ea0a74007866e9257033c0908ef504fe3c44402868b04a6087c4bd899f0daa1ece3d98529250124761f1928491ef033c090827f1e223bd400382531dce134414b8503077a3c5c34588050e063c2c1f18459108e3c543bc83590da222764778881934e25fa423c12107c611640678ef504fe3c4478b8805000e0c943618c8d04a200741c1879d1021116609089111dbe11647734703852e244476f8ee705e64a44381450392223b7c776842d0a051c0e0678ee702423bd4268827f1e22244476f81fd000e094c14d866d91ba21ec4758cc306b1140e067812104fe001c1c9879119510e4e67a8120852f244476f8007043e0a5c776842d19210a5e77380cf02423bd426889111dbe07f4003821f052e3c2c179842719020a6c11e88dd254a21ec78b891d07250a5e09089111dbe001c10f8ee7052e0f8c22cc2f705ea3c5475a81e78d860194916412192221c0c7698edf03fa001c0678253043e3bd414586a103ce048477683d1046a234c43e88df11ee1164780842d06de19b414d44598462244476f81fd000e087c41f8ebd02a20dc43368795053a3c5c05583c325aa3aaa118c9111dbe07f49518c8b085a02ac78082e31d5504860f38ef512221c0c7698edf03fa001c067825302423c2c1ea823511a621f446f82312546109c78082e31d563c4c0558709053908c6067825312223b7c0fe8ed30e06079c77a81211e160f5411a88d110f6247477384c5000e087c11883b5077a4a447808f17072720c422d4231819e094c77a8ed302423c2c1ea821f1dce13144888edf03fa)))) (q (q (ReplayFast.packedGroup 6 0x185c0df5371832a06fa9b7c75f0eb2330a9b6c061050d4dae30985a8a6d312b40ef4eab89f63aac2ee5367831e0fec0d85365809614529b1c61703bd4d860b487ad0bbd4d7e0d087f9095a0fc29aec7f9095a21729adc01d030122f64a688bca6b34be43285357808a00fc2c15355808e038a9a9c5610afd24f63fa83770f4114ce2fd893d0a654d462b287470b414d3e4b8897ca69b17342aa85510a3613e443f86d90bb54d2e01081808a6b14d44aac9550bb54d2694388548b3b48fc2ce8568a00303d480053478ac616029a2c51d0b214d0e368896912f94d060228512a67f02c4075499d8346267299ec04b01d53be60d48ef8a67712bc98f530189f64c042ee533982b2077299bc19b004d4cd632685a88fbf1a8c28a47d98fbe19d43ec5333a43624ac1b053318ab21642997c19b02c14cb63618250a61748fc3b3443188622592973c82310b12216442896aa5c71fe442b52bf8d3e145293bc23d066549c611e83f4a4c31c44157525580a21a9c11452438ea232ae4118854937315642c749b38abe168a4d7c011113d26b63f888149357010402285ea934f018c30c499d833a009a4ccc6db24e1265e30f930a932718949814989a5c64b9a4c2c1a11955247e1c6891e91ef09c447b49798cbe490a443c2c7110d25de2d8925492eb196c93b420b8d36082a14bc689052d23760fd88dc90f71a4c43d497383fa4afa494c1f924c108ce0fd823286e307fc1b8437383fe0dca11bc1fb046d08ee0fd823a846b07ec11a429d83fa0a7214dc1fd0535140627885008a0b13c4282420983f20822107c1f9041d177e2e685de8bb717342ed420d83f20832103c1f9040d0176494805c920724a4481496792e6259a446c973111900464d380109163269c4584893934e224a4b4c9af12d124b64d7892c918f26bc4634971935e26223cbc9ab0f2d25864d5896091ff26ac47f49639366258a4a1c9b3128523f64d988fc92cb26e44b2491593722452493c927133125be4938984926b249c49a489792e2225a492c9971249244e4cb89129167265c459466f935a19ba4b6c9ad1325229e4d688a68f2f26743cb466f92ea19ba4b5c9790cdd25a64bb866e8c6325b4318496792de18c24b2c9690c61258e4b586308bf725942fd496192c617ea446c9670bf521fe4b085fa80bb223402e401190fe0042995c6ad047307ec11c5329855619fc154932780420e02916c61b0ca648b2992c19503bd142632a850899f3197467c52eb8c4a4baa991c823258924760fe891c9dcb1a947725257877a495a2a1c6c30a85144627985108a2f13cc28b47a18ba61e820b0c5d502c117c62e785f08bd7173c2f545ef8b9e17ba2b4c4f70ad1144e27985128a2b13cc28a45a38cb6168a293c4f50a4d169632d85a48b43196c2d045a78cb6169a2d4c65b0b51217632e885c90ab197442a48598cba2162990c1992469078e32f81e283bb197c0ee41df8cbe077a42bc65d10ad216e32e885aa63f208c95b52af89424aba924c7f3249148be32f922ea63b064c0dc52bb9026204495d87eb24e14c6e41588290e9633d478a881083cb197c0f253198c424c5e378880e83c3197c0f04eb987563ae298ac18f07c114262e787cf0a1133e63fb8cf8a6271f3c3df8f0ea6231ae437f530f8c2e06ea986c65b0a3e1862985c1bb037e05d49514edf8cbe3b7a497c53d0c3122be39288af125d4c260499307832a27024a2c9731289355e28e85710a62355c4a153058d421bf2981c7ed1026205c3de8cf4a603255429752ffa54a202297ec0ff020a009a97dc22d21d54be641388250d094bde2d7857e927726ac49d52f58f8e106a979c82325e312bc96252ef8f821f4478748f9934e23e2976c7c710254bae3f88816a5d31f1c408488b9116213a973c65d0ea2215442c86130ff212c408792768bdb187c2f64c878cbe12b464352e5845a440a971c65f0ea2043442a861324ed4b862c88947126d4b7e06e80268bbb17342ee52dd8a3a14ca933c61d24cd326e3e387c519354b6e40b86bb0c314b663f68812a5a728847884885802225c444245ed8fa617b2968c0930b7a052a92ac51f24a94b3e3118093029a052c05880eb0096011c2a786150371256e4b9895a928f26e44a352cd901e492467a52c58cba4b12933c5cf24cd48b62e7922c9927173c64952c58ea62162961c6050c2e204a95dc7ef0db6203a2f4c6571079142628485e8a57302d47bc52b78cba1fb442b52678f8a499a2f6c5cf0caa17b24cdc1950cbe07740df81bb01fe266a91cd0f104f648e24cdc173254523a611683e082ff266c474417782fe05dc01352b18abe19421f7c7bf0d090fb61f6861707dd4abe3fc9280a55b066430f81baa503197494052ab8b32047a954c09313814a9636c89a8a547021c03f8026a543071494b529b8c4606ea94bc3df252310f448389179366245a947c5cd09f6176a482c9b912094a363ac9286a51714744afc9b912be17ea943c7f30fee1a124a6c99b12994a162dd8584a503208c42b52298fc60ff4914527d88c213b22f6c17d0bd949e69118026a4ef16d42d352758fe2204a938c6e50d0a49ae413883c9ddb1a841114cab8cbe127c7768cab0396009a933c6550bd9230649488c0921326ac48452598fde1fac34252558ea21682929c65d094e215c32781dea4a320ac4148684a49f) (ReplayFast.packedGroup 6 0x196c32f94ee9c470bbc32d865f05e60bfc7118da529df02ec0328122a9d753ac72f8e2d04da3732a76c625102d53aea758e3d04e23712a75c26904ee376aa74d0c323c609b48bb54e7963e0f760f48abc87b70f742fc83daa9cb09b41398ee0a9c702ec18c82aca9c300dc280926d0199537e017921aa9bb1a54a6a94dba4ca1c92a6cc6ab2881535e05594d0a8831a3ca2094d5806a486aa69c5412505534638582f7299f0d6ca66d2950539532e02d86ad05f653261ad92b3046d24d633086670e49226649a8898a83f128ca0f45938e62164a520ca41004d531e30b885510ae1b0c19283e904a153163cd837ea08f411c82990bb072a46aa9e0c68128c24f043b154c383b613aaa34c03f027651a2a60c3a10716424a823d4c1208e0e8485654c187120e2c80954bfa97e0e841c590b0a97f42fc1ca91aca97b16842d4813f0b9152ee30e86550f8a489aa5cc74d0a4616829acc65726b152de2a2869f008a145aa5ac6150a7a06e205cc1590172009aa59c1a1093e078a367c7e30d9e2022a58cf7b212e0b648c054af85560ac405a82ec86df1e541b754ad808a1a7c2a28514a957476c8b7877f23b1523e16f804901d52bfe57f83f907f62b8257fcaff080a316aa45d48b16693b2ea4790bd20f6098c765548fa91e095c1378ed4a91f3bdc12c91049d9b1a8c20d4ec39d8609b413082791d813b0e761827304b63b32761d48f1d8552a600b80e4a7b71c449ed54a78ea217043c854a58082027a869d4a5294e434c16890c4a94f0b2416691eaa94b42648c482d722f1528e3528222a943232437d549f80920882a4ec0b524c1526e388899e982b12242438c14a91b0a44a465499a122437415d90a2a92f3d4c86e82d32145525692f871124661942a39c6550c06518c11486730cee51caa49ca6303d62c9aa48c08d0106009aa39c655104651cc943548f84ce41b2a46c3352105522e0f48ad2a9132eac5db8365172d51de0e29411091251daa42d4852912459415a90b0a9130aec1609092a90f00840c45485a26244741669084a9070fe4852504ba906412c85a83a52015412e1d183a12095520e8d7904307564292a40d4811e8e0ad47bb5481857e0ae4849547f804a4a1aa3ecf69223a0b2c842547b808e0622a3cc019250d51de4838917087151d632a94738f9e20f2a38c089029951be0f88a5ea8db129c97e46298c522582a35c04b28d302c407254678f2216643c45465809a17c2a31c04d00a217aaa30c67d0d021d9aa2fd3130f1951669139459248151761be879f0f3a215aa2dd241244e056ca2cc04f0301515e00980e4a8ab18540cf85a328a7159c0134c938c36324aa28c4951115513e023804b0bd5222e39c851d0ab2222a97ed43125f9513611f832aa5fb4bf42abd43103c607840cf8556820f4a1c42d41018202041c013544b81120204013544981620472a23d251251b215c9468858a88b16c43a8878ea88719d41be54418da625bc467543f92762004297543d8c0a18542a9543b8afe192c2f441098a4a04242d1543983d22c8aa1bc1eb14a150d64328ad6a86719fc3ed5407812a501aa18c1cb0336077a9dcd3b90a0150be2de814ca65f072c997542d838a113440f941c9d6b12240c89411038a242c45f81d492b7177c4ad8eb4a857225c4c1542983961942a13c5990b89509601f80e4a84715642c954218c96216299bc19f266d507e08581e0a83b0d9424492912821506e251810b03c55066301860524a5505e2538856a82b1d4c3c445338a3a14caa08c1912821504e07d93dda7ba0752a08c4892451503e2ef895b0761503619082a8a817498c44f540992b64fcaa03c6f50b7a1542a02c2b5059a0b248a442bd857a0b048c05403a806501424c848f1841501660b8491198d500ea00848b092e3062a00c493090e12546174547821e052a29cc5470a7218629ffc6bb0d72186275ac44b1d69232634e841a88bb0824464845ca7fb04340ee53fb8cbe197425d53f9831e48a29fbc4fb0bb94fd6098836092b7256c48053f3889a3ad294ad29511d94fc63e8841aa7df1d4c42d53ed8fe23b5a9f5c6db1021062e32b857e830b062c00b8184a6371fb442b931b10b54fa635e8250a7cf127427253e5894e4c7a9f1c1170b514f862cc85c6a7bf1bdc2e453dd917a16529edc0b505594f662d685a4a7af011414f53d589ee19429e9c7510b414f46252876110b54f3e3f892d90942205c42b885b0f964f3635b9250a797185c0f253c9848a009a9e3c6b70d3a1a129e2d25110a91bbe11e82868dc71b8c3778684a78708fc14253c1894a215a4b5c96b103214029dfc6f7102d4ef637b8b3aa77712849288856a77324d4467475d8eba1d5c34253b78fc60ff440453b5839a044c0ee53b38a4e18629d8c81f12c94ebe33d87d6a75b158c2c353ab832e02729c6c6550f8a4e329d4c0b101c54e9e28f85a0a74b06640df53a39dbe265a9d0d2f910794e7e19092469267020c0cb8932a73b024c0db539b8ea221529ccc6c90f114e5e2dd8790a72b012c28953938de64ba29c8c04b271f1a8c28b538d8c4a4aea4dcc51d13714e2e31293898de6205a9c3c09105194e160848026a7071bcc408538183ca04460888115004d48ee2d6923aa6ff1fb440b537d812206da9bdc82326f31fb442a5377812206fa9bac6ed0d091a9e353829ea6e7)) (q (ReplayFast.packedGroup 6 0x10a461484732a0510a6215842508521c1c32f848b109a1cd43968a090cde1c8c41a87970c612a1e32e865f03a6212c61743758cbe2ffc1ba81d318010dd671884710cb619742128e2906ea38b425f8c03092231c450b80f3004e036c5434c038cbe138c6014bff8e0e197c1278c5d0d521af471e87710e7a122c2488bfe908b38fc3838e310cb6190432e8633003a091411f8c5d084a38a41c1879b1c8a211441a872318fe1cb46374c5d8cba197c6008c5d18c5336605a865d05621dac33c867f0d02390466c8deb29de36441898bfd1bae00741208383280638a42128cd69baf11c41c2860f0c2209441e683f11c5a0dd425f841d004e00fc0238d4b035a36ba66cc65b0cbe1ac4187823700aa016c0918d9098ab35dc1734bfd8cba197c6268c5509222ff254ecd5b1b723a8474689738bce52da377c05b046d0a6e6bb8d671bae1bbc54e8cd91bc237146e08ddf0e120bbc159865d0cbe0b9c22f846529a21dbc270835911de23ac96b927b05360a7400480af1b120ca41938dd512e636f461a8489046553463c084e10cba349ca66c8611a493366a878a9d19b21cac32d865f06620cb405880652a0a046a6ecc1af00e9336654e8dc11b8a33641918d89015e0acc3bd813129a133661598a9d1b8a1cac177865b0cba197c6de832f0d6202c425a877b079a08d492e88eb06b6049408d805f0272350a54ecdc12a1e371466c8de10cba197c25b8dd505ee1c2c42584cd153933666e2950f1b82196c32e865f0d6e1db4173870508ca12dc6ea82f3099a2a744308cd899c31ac411b4a9d85662a7409294cd015e54146c44a9d8cb6197c08f8d8905ea2a72377cd771bae37643778dc52a1e370432e865f19c2532625b8dd499c30bcc2658cda8ddf33846ec8d771bae370432e865f29f6371437794c9096a37542658bcaa9935404a7d4ce19bb2375c6bb8d672992338432e8dc5254e2f2a670cce11b82540432e865f180a07ac543550188be376c1599500a99335dc6b38dd71bb2338417781a71bb637041598dc51bbe0494384877f06b623bc475889324f60a740018009015e01d4a648d8899c3541c9c38dc10cb6197c08f8d89153a0bd46e24a9d8cb6197432f8c1f19c203cc54e4dd99aee375c6ec9510a807197432f9402aa23543c6e0865d0cbe373425b8dc51baa136c1798cd10922306aa87c45f05cd37666bb8dd71bb2377aa80c2871b8a138c19183251b12378405781310ef2534295ec4b51ba937661778ddb1b820acc1c2865d0cbe37646e8845f1b8a1dfc4b984b5079a1bbca7d81a71b9a4a9c20e8359122623c2953c4db1b9925ce6ea897324e313146e6497385de183c308865f06b223ac93d89730922122c60192711845376622182e69baf35dc6b382b305c237446ef8dc5254e376415192bd09aa377c6ed86891b8a1dfc15182ef05c23744159865b06b223bc476888125ae25c4a80950f1bc21e2c38386ab0e4a1b4c2b585290b82036c0a08d430a5a375c28a82970d4620d46f2550f85de0c8418d8d891b7a016c3568236aa03377c3bf835911de2204344950110ca1b42a80c65b0cba1aa435587631bc14af695e8dbd06360c5c6f0884b1ba94af6177865b0cba54046c4950f1bc20c7c35b8dd50ec613043b792bd0cc2199c4198c42aa1f1dd435892bcaa030bbc05a865b0cbe0c741908dd51bc213043ba86b106b223bc96b823700aa016408d94c98276350a6eccdc51bbe0b846e880b50566196c32f8dd92a1237843ba95011b7a0bf435892bd1b12047c091812500aa532295ec05b046e497447592bcaa0354246f08dc529de36241818b3d29de362414095091bc2371418182e11b8a37446e684d11a8618442ff81bf035e13b457b4dd985c23744159950129de3624a85950f2a2237640a0828caa23376c6f086ab1b8a0c0c6ef87070d121dfc32d8dd91b9a13441ac88ef11da22044b886d30e4a14a42b585c0aa1f37146f0950d86062cf2a85c65b0cba543aa80cddf1b8a376c3bf82b30cb6184432f85ff2a02362408f813b051206fca7d55019b7a376c6e2813129954a9e6bb8d671b8a377c05a82b30cb61974a8095072a1653bc6c4950d1bb64a9c6f0950f8e221b0c3b652a78efe196c32e865f0e0e0c0c3558c1f19c21cf4079896d254d5436a778d891b8a1974a848de106062e12a85cdc51b7a0a1ca848de10e0e1dd417e8994aa13196c32e87110d6e1db2a83c65b0cba197c6028c7118aa03ec6c4811f2a0b04f46ec55019aee359c6e28ddf05c202d4159860f0cba184432f95012a0a378418f831b1baa36f41fa8dcd07aa30a2a82c65d0cbe0bbc6e882b30e0e1dd44ca8dbd062e3754260950389d230d2a80c2ef1b8a377c6b380b52a02540c6f049958cb6197c4ca5501863e0c84a8055038cb6197c38387752a0636f44cac6b10e7a26544b692d711d608dc1ad805500b6049408d8d88aa070c5c18c95019baa074c6c44c5d892e3172a7fc81710261b6c78a54f992de236a6c0c05f023535de10894fb0422190430886330bfe35dc22181bb078e53e46c38d81108a20d45a84d778c2217fc6bb81baa9fb06eca7dd4f70cbe2c726bbc3c11aee53e610886110cbe17fc58e89db03d207ac55d8a59037e05cc06a92a2a9ef07a455d54f583562aeaa66d4cd06ad53ce361929ca9af1dec159813729ad53c601a8206a9df) (q (ReplayFast.packedGroup 6 0x35ec4268a09074e360a426c2b3109a360c3778818909b0acc3bd84cb109918c632e865f096e12d4177831d062e0f343184c45851e0ba2601c35903ea0d6a40cc4cb06b1000e32d865f014a000c08d8207024a231c476835a89830c2c057829c886f13046b784c1070a0a6c159802f040e231493d925d06ea117c32d865f05c238fc701845d1c6a10dc18582ef060a36446018dea886f1c2434a8385005e081c4678889119a225c40c88c524f6196c14e8009015e364462287250ad610dc71483b71b5e38b40d6807900ea14a409285c11c75117632e865f08ba12da622c65b0ede1dcc7208e3b027a509c2e3856b0af214a42808e3889830e1414d82b3005e081c46388ed118a49741ba845f1aee1304174879702720d5c43c835a984b0acc26683568f2f196c32e865f05de12dc3cb82f305fe0be46124a878cba197c241848108ea30ba3cbc2ef0cb6197c70882f505e2366c6018df289830acc17084c11b061dec5048d1289830e9c3cb86ef1afe0d6ca84812f0642357a1d3c65d0cbe0bbca8584b71ad20be46bd43759aee0bb46bb829b06ea13041d38385056600bc10388c711da0b9c32d865f016a2a1c1778c45024a04bc08f876b1b493116159837509820e9c1c2829b005e081c46388ed1aee0b9c5438c4518e1351602c82389a7f135c7354c7185660dd426083a7070a0a6c0178207118e23b473b8e9d09aa31be3c08360950f04e454343a79aee0e9c1734c018cb6197c0588c6e8f2f1e5c6b4831b2a151e5e32d865f0d5a08dc02a805b1abe02ec1908122874f13041ba829b1aee0acc1c2865b05da02d41d388c711da1e5c1778c01188a357474e8a9d1b4a31549fa876f0efe3a6c74b85490282171a62ac4d11cc9311605a82ef0ed52a7632d865f15393006177865b0cbe39dc6a8950b1be20bec6cc8a9d80be048a1d3c209074e1a5473a479785661e5c0928a8786ae0d6c26a8a868f2f0acc1c2865b0f2e0d643b78a87074e231492e86ef1aba3a743bf8e9b1d2e15242e346ef8ede196c32e87110ed2150c3b183210d521adc54e877f1b461bbc6fd4a9d9bf21bbc6d04a878ede196c32e8e751cee1dfc38887630d6e39c23cbc2b3070a196c32e865f097a132c3cb84d51cea39dc73586950e22542c3b684b9041237c435483cd118a497411a47978996135473b831f1cd513061ba829b05660e1432d865f150e300462a80b50f2e311469f8d4506b22a7408f811b063a017c6a984c11aa12a761c2829b06ea2a1c60082b318aa1e5c6228d3f1a8a0d6454e8c71099635f46c04d458eea35146ad4d819be20c5c7354d7d9afa1354098835698e3360463887b3074d34fe0928d3f06b61dd46ad4d7d9b46362c3ba831706b213046cd4c718e56197432f822b0d62211411a83331b460f343ba84b5097a0d6254ec2b305360dd45438385180231543cb8c451afa34fc6a28c7106b213546c043a783f2082c1038209074e00e43478a9c9b0339d46cc8695108a1ecc1044d3f824a050469f835a98e30acc1ba838505362a1c6008c550f2e31146388d7d9aa2356c3ba835909a23532638c2b305360dd45438385180231543cb8c451a8a0d64638835a9a8b196c3b787750ef234fc2e385491d3131c61ba8c55026231c269ec4c1098a395a622c0b5070a0bbc17e830318e234f46a08da3007e1dd434a870706c2082409288cf111231143924d3d8cb6197c08f94ef027635123cbc38518020acc32d865f1a7a0bbc17e830318e21e5c08f8125027a34fc1b04797805e081c46788891b46366434a87070f2d31c663894ef09aa37c269ec38518020acc32d865f1a7a34fc1ac835b024a04bc6cf8e6f023e130418e8e7c9a7f1dd474a4d3d870a0acc0178207119a225c05a8c011a7e14a46be8d3d024a04f41ad80770eea015c6d14d3d8cb634f42e24d7d805e0acc32d865f01be04e41ad80770eea015402b811b1b4534fe159865b19b2037c2e38d3d8ede344e09c835a99b3196c2e085bf0ede04941ad4c7189aa3662637c13b1b01318e3bc8c398d561b4a612cde91b1e300e03280b1024530060fc82b311de498c1058207041200bc5ffc0390d1e1a6454ec695153a3a62543cd7705d925ce10389730411282617782fd060635a4a778d5e909b0d64177884c92e71a646c3868f1afe1a6c6be802f007234fc4b98d62909b196c32f835906c20c0c092811f1abd211602d831119c11f5632e865f096d0dd66bb837505cd117622e8e41064a0ca46f588df1b211176177870b123a0a746c880090646107e6708dea86eb0dd471a8d6f053635dc15983851c7e1a5410488c524ba107c177831d062e0c7c6c88deb1c82016c670441f9c621cd405a8e35070a38fc34a82091196244c718860f0c2252bc9fd86730cfe1a041e68e2d083a107c3ff81ab035e36bc22e8d4b105a20d472287d5077e05dc03083f28f2f1dcc41987228e6b134c71646319ad2357c02d82328857122466b437598aa0a6c15983851ade38c471f869504122314465925d122633641ba8deb08520f54716442985de08d411986b100b639041908d9086eb38c415983851c7e1a5410488c524ba232c4898cd905de233c444896d016a07e432d865d0cbe0c6c18c8e411b2221141ba823d150e10a42158c3909163092215c65b0cba12442448d12885316340e98d3d1c6211c4159865d0cbe) (ReplayFast.packedGroup 6 0x333a5a4c2531c6a396c12e827504ee2d246f94bff97fe09ec1378dda97ff35641388d4297fb010404e45158d7a1452504d4eb14122ffc5fe8e2c941353ac1298dc51b9a097413a8dbd1412350a5ffc25304aa09a41358def141235325fec25704de094ca758deb1412352a5a4c24b04921af40308d58953b01841244a0980c2265635e824c906320c473c882f1ce920c641988311d4125ce71888311c8905de59e80fb1691000e001817709d9237e430886518f51bbe09b83608853049c02b8074874f218463e429b87a22d02001c17711be12fc4b988df053605dc00180c505660e1417286ef062e0c7c18e842914120e9c2688dd11b3226546c043a79b8a0e9c3d994f0941337346ca8def132b53c44c6c7b310891bbe37788de92e705dc3ea88df0dde12fe69e8e31097e38b2218c42f0861237e30885ff168a21340f481eb158e4ddc532484d8cbe2ca2423c1f514ad1e5e32f87971033121423f847918411e5e32e865f0f2e341c23b8c288f2f197432f847308fa30ba377c1771a7e38d2331d40b019518c630885ff29f91456126801f0d0910a673b8c551c810a6e1088b450cbe08440f68b1c82ef000c159860f0cba184432f845f053605dc10882dd076a2d1418583f10852317423b8479180910a618584291c690c2e32e865f061612da214c65d0cbe10a425b84db1cb510a6177830b1c223a0c09b878101561c24a67430b8c1e1974308865f096a0c8c1f94177853605dc22f80030cba197c6e2830b1baa12dc194831d1bc2535c6e0430b82ee3714265845f02ee0a6c6e2830b0006031417482ef0566197c15083190642377c6de8de10ef61c1c3588359132a23bc96b823506e7125c2458c2a861749c415282f306020be46e08de12a1636f2152c65d0cbe334460d849119b50a6e001817706163624053845f05660e1432e865f1b8a0a9409b829b000200140198da7254e0f141db83571bca372447788eb0f2a23e4453837106e603f41e6848925790c2e30885ff04220f04a7e42a582ee117c00182b31b123714053813705364a9c1ab88ed0532032a14dc65d0cbe0bbc17f94c882ef05dc0018201018a0ba20bbc177070a0acc00194f1118a229c92e820108be0a6c152830b1c820e9c71a841f1bd610a46c884c5863253ba214c0a700ae049c0e980fc883f016467043a78cba197c25b84b5062e0f342148dea8617197432f830b1c6a0c7c25b430b854a01b432e830b06420c6c6c88deb014e015c09380fd0852125c23e831389123472185cbfd2a12542c14442a58cb6197432f82ef096e38d4a0082a51c821c443b6950b0d5235146f542a585de0c4c1878d9129de37aa14dc177070a0acc00194f1118e23b422f865d0cbe0c2c09a829b05de12dc3c082ef06c22a1c1528e850ed65424a8580bb1cfe37cca658d9a854b0bbc18182fd1b3653bc6f9429b918e23b4159878106b505de1c282b3000653c446388ed0402117c06283a705360ba41528177014a029c20f8781026e0d6a20fc65d0cbe0bbc25b8a9d0ed6366c1808da4854b231c47682a5026e107c2628d5305de0c043b58d5c898b231c47688c524ba0acc1ad877b0dde357220fc2b30cba197c25b831f05de35743bd835a854b197432f80bb0542350409b84b7098a354a0bbc003018a08041d3845f006a0e1415994f1119a49bc174829b118e23b432e865f02ee0a8425b80d10ad615b409b841f098a39f473d85410549131617f8c24854b197c32e845f054212dc159865b19b216fc17f8e7b295a0a9220fc0bb0cb6367c6ce94ad0a820a942df4177870a53c4466926f006a03441c294f1118e23b431985ff0ad615b420f8e8909e652b40228e930efe131429485130a2a19cc35182b124820bbc0bb835b00be04ac6cf44c5a9b2510474b86ad0ed60c6c6fb441f8ada15ac20f85290a921504745877f29b2510474786ad0ed60c6c6fa441f8cb6197432f8cd90b7e1704177876f024a04fc25b876b06c22a1c6cd83031d090a6e0018035070a0acca7888cd24de0e9c14d88c524ba196c306860f0c2217fc6a58e03083e03442b5856d1c7638dc2a085c1024a032a152c65b0cba005415282a10a2a19c4260c76d0f11107e0528009014e364454e82ef06420c6420f8e4088bb12342478c34886f1b0c12643a7861638fa1bac3d504690c2e1c282b3000653c4100845f018a0ba409b88c711da231492e82b306163a741ba86ef06b50dd632e865f05de12dca858e8305f237ea185c2b30cba197c3bd835b05de0c0425b8e82853708040628c4480070acc1c2865d0cbe35dc14d837508be10dc1d382e10cc6231492e927b061611740018d5b1c3e3a0c60084b71b46237c48e8dfb064a3a7222ece0308ba38d2001c2b30cc6231c47688cf1112231493d82e10f2e1304384829d015e1e04052869506b61c94092856b01ca004c01f80031a8113066a4878118020d6c0988d8e86170e1433188c711da0c2c31884c11c3e1e0440c44c1870a198c46388ed118a49ec2608c011ab613146a644c18982368c6ca84c5898a2632331c1f90416081c5ff820889830e1446f865b0cba130448e87050cc61c241048e9d1bf6231c36188ed0ec6398c3b792b48c63352c71f8e0318021a543848d910412211c260430b8f2e352c7018c01061636421d3c2b31ade25cc46288c724ba23b46228d6d0c62))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc27a93d29aa7119420d4d4990f21a144398d4913d5354630185ea9a9b18942e884f50fe2352e0cc86189a9321bc4ff84f70ba200940118d490cba13ac41184a7039e19444ec89fd0fda07a44e68625102620ec2764d4990d228126a1c1a107e9350631093be9a7f1f1c69ec62525b134ee1b294829a73474c86a83892369347619d91288acf040c2b385a29a273b0c765462f8e564e6221dc5e70a2d10e621d862f0871337e370937499b702eca064cd98036038a66bc74f0e921a12667c4b7047a0fca63fc013002a048a63ec1e9286d307615482ab002a307246fc8df18fd31c6403948a98bb1c5c3424c5580c20262622c14101c530d61578681004d30763398224980b02d41544bff8d422d260248224950f38b41698e6292e71af4125491184da0b2c59d48f9878a204a472c6a10506010c11248e185022442418cbff10623732426c8cd112e01d2418cd4d04e6397a28cc897119912fe4358d3888bb2734213c1e913b10c4e361824e8617152404e4005862e1392001c00509da000a152c6410c7e1d2438b4003800a0a940018313097e146471a830b08ba20c41e388e08617197c32e83130a3238d425a80051c6212fc152800305660e144b9830b062e0c8c19283e31c0636447208e29085a109c4308d1c8a3321340018005054a1464418cb490615146600284bf11c20f1c28c883117912136001831311ca001425f860f0c2217fc1f88a8707762132472c65d0cbe12d447c88e492e7001425f83130c1e18442ff8973180a396c1f883bb037636cc0d58ac692e7001425f80030c2217fc4b9884c980b0a9430785ff048e0c5c19288130c8218fc4f587171e292d2618b82e6950f396c1348dd494832f1c4328bca88bb146422e46638cc6083a4b9c60f0c220c2c1dd83f291f3094c32e865f096a38d472d825d04ea2a1a472ce5b04ee39fa470c6110bfe21360dd884d0f2f07a456347358d7a093a22ec97308b912fe25f84d50e6912fe71884db1cad0c4e00284bf0625199615093c88a33190431988408627197c59485190cba2f2a002c65d08be0014189884d179614662488bb08627131c2658e2c82c3197432f879702c20dcc179c313186905863cb865d0cbe308c68880ab8922340a002c65f0cba117c17984b5054a000c1598385015614643328dc51ade0b8471f8e030d2a058418583cd06460c941f18d911c82001471441618a3235bc1708e031c7e02ac6e2865f0cba117c25a82a500060acc1c281611c8a0c8c19283c51b2239046d788e112391996179865f0cba117c25a82a500060acc1c2866504d223940b08323062e0c947058e691b2a39941e2891d1b62398c470c8e124c624a2472c00304d202ac32f865d08be12d415282b3070a091434c83cd06460c5c19283e31c1639246ca8e65000b1e5448e88e124c623e4107800506e1199617985190156117c23282a500060acc6b382e11bbe3704a68876f0cca1a441228323064a36246f0891d11ce222441792308ccb0bcc055846508be14646b38ddf29a21dbc1708dc10e12197c32e84b5079a0a94177800305660e14320863f02c23794191832507c6091c1e28d890e2e37846e494eb1b9a369c48e869d04ea054447088e724f6350c47c8889124e23ac01f83710f261994334868524621c9439e80230ad6218c072812506b9146605582a500060314185831705d10c2e1228e2d1b8a095c6f54245848a36f41348dee848b097412a8dcc82c3183c30883f30772307472240ab8cbe197422f84b5079a0a9417782b3070a190c31f860f0c2218cc2ff821b05ba0ed41e183c105c60fcc185816124820c9412280c3004e13cc2c380ab1c7e36bc7228d6f0a3238e2055c6330bfe49040558d871c4e3a847518e910eea221e3498886815718cc31f85870c86030c3088161015636ac70f8d6d1c2a14662ec856d148102ae47280ab1ae2358c6c185191abd23967298e9d1b72368c28cc79502a2247428c8370815702ac384829d11c2239447c926f169200dc2b680d0969339446da879502a20dc2179c2a505de000c306860f0c2218cc2ff82f31baa0b741e183c105c638d47088e831cb63a1c9208d7904ee09d43c086911cfe354c44394b71cf50bce00182f31cb52a1e6f98d5312231af424cc061049d10ae384829c85e709a471a42a58006197432f82a508be12dc24c82f30855126632f865d054a117c25b800316ea2a1c215c60f0c2228245a483b507e10bce32f8a8705e612642478c2a85e7197432f8c35091a3472152c42b054a24440018253180a2d2418082f905e631146f78dfd1bd209dca848df8988b0c0422d8e22980b0a949fd47d583d22b42215c2a527f6000c152842b16910a9627682a486ef07a459b42a58faa301410e89110006197432f84b704a6183c30883f1054a0ddc72d827704ea39fc6a98a930a291f5630786110faa0fd2488c4ed0faa2442602ca090005244627682a51c69117632e845d10ee238e4358d3a88bb197469688651a510a9632e865f150e301422e82a488b71b0c1254427923a238c488845b084e10b471a83e31c5130960328248983b39a412e8dfe980b3074543ca871809307632e865f054a30ac24c8d1c9533196c32f8a99183a03cc66f4c1f8e0e1c92602c65d0cbe301466b84851831301632e865f08ee11e460f442b8cba197ca018c1f0856) (ReplayFast.packedGroup 6 0x54960cb92a8aa47208ca3a93132a434924787493b929624ec298551f832605cc0dc52ef90463b4a68cc82329f64bbc42a4591818a1642685cd190912342aa8ec8231311546e91180eaa6a70254a1746e38cae16e404a922d0a0e1efc2a893530dc5490692085f10c364a0a2cec59d10ad546601786950419545e0ad804d0311545672881428877013c21d448188fa1202a89c28b050a1ba411453738c064dcaa88c5bb01d5543e9598232aa17249c46d55098bd61f7c9205507809a0882a82c143029a16cc09140538c4605ec0294591828603bc2c84c29890a30a2a81c7532a0316ec3c654fd84be107aa17c5b9285d53ee41185e8a9df043c3aa8974a9d70844a4c45318a3a14c2a72c199255123a60c8849311d1537642b88550ea612c24d9c5af1365536672882e4a9af02440a654d1894213aaa67cd5b058e0b4c88f54cb8112050aa64c05f004d531e04381b6a96b16ec0a654a797da2f4427d8bdaa93302440df828d050a065c9f4548f811a520e0bc81b6a72b15e49ca547780fe39440a454538b76160a667cccf07e151163fc84ab10ad12062408cc6a88316ec0a45437957a084455d5433812a05329bac0650231142e27d93751371014e28589ab289e518c029542f81be05329e4c7532791248e2f589232481509e2de8790a83b2cf41a78a5c8833100c207841915f1125e144814305d20c6412840ab892e02aa9bad3750bb5503616f80e6a817208c70a84b110ad500e3e887c10d09500696b889ea7eb1c542b4452189ea1482676c415081233b29e4c7f9095621729e0c7f909564fba9d8c75d10a94ebe3fc8854a70b258c45c4e7189564c8a45ec0fb03aa22f47385375929a2562745c7511d154db60a6859902854da635282e8a6930124747531d8ce24eba987d43d03714b26361828aa57f1b1c12752bd8cfa1a0c3fe8e64a56b0a14490828c9b2b19f427a868109ee3652953c05f023149c625293eea42f0fd41f687f50701483e049942e8d4f01443534ecd9d9a1442906ccf92941477e026822683fb07f40ff84409a3b0a4438e8d1ca3b3056c1c051578492092c03486c6a2a303041585145a4be1942040c08127853afe040824105093a4e75f8e92872345ac1c8915aa22f0a3414286bd2455435629f92bea03319cc33f87d69df312849714ebf835606bc75f4ecb87da0fd40ce83809d8745cc8ef877923c90a7e351804b053d3a8ea5f9055202a3a861c490489d3b1fe442d4e9b8bfe194274cc79b1a0d3a4e77c905481cf02d40734e9182064e12747c6a5044d0ece12c83b29d1b01840a54e8b8b6a1692743c7511d0d3a263aa810f0b493a1e4bb94450c96159437393489cff39fc1464e858fea19ec9dd4e7fa6da026a73ed4a70f1119961998665066139ee41188429cf3129c08681e09cef147c2b34d078d4a1f5a617c67328652a063d585de8d9b0a4421f46cb8d961b345404c2988fa11dc6834819903230a46174e718e62508a737c6dd0dd24942735d09f057a44a2734c2af0ce608a2732c4f50ba2186272fc65d0b9e195441192229caf07b44ec4e5181aa036c0134e458c3e05d498e484783da211a720d4991c820b3415a91589c834684160912a9c7f467490b82bb22ad38f67c285d91e6138ee71d82d30572454271dd18f058e449271cc6730cf21bfa71bc5fd0c1606ea713c603261d151e2da85469c473cec79582cd1e61135630485d309970e041f944c38986134c26384db22f1130e261916d09aa470a261c4cb098645aa6d7c0931b5e360a614c4771851387e02f803f01393856411875310a938464f9802692ab278c013452f92aa14ba03ec17d26f901ee03d800100f9382e0e293b09bff06649bb43cb87960f243cd83829417282c0134dfd828206da6fdc823095e215a6fcc47908e62eba6fbc1a10952078a6fac64d03b930a62398479185137ce16c94dc8d9f101c3674df184c2532a6f7c36528ed37ae0e2941c86e711fc1b94de988be13a26f2c27129c90dbe1c6836e9bc3066c0ee4ddb8c0252d215ec2b5057933ee1fd8cfa948b19745224dd788c24bd221dc6a3087536f603494c69b7302d4a474db583424da24bbc65d12ed082e0fc820a90f700dc43d4589863616226d9c3c72591142630d85088b4f169c2d2852528a516763fb87f324a23c3c42c458f8a3a163a05ec651017a1672404c7e3081220226d8c195037e3b7c9514a4d8ab24d1251eca4d10e221b451e4a4d947e21dc5264a458ba213d431287ed0c3128968e58f8f0ada471250fca1f144a291438e8a489b5f19f433b86ff1abe1bea521c0910df9287e50f87190e3e288a50fca430e36287a6d5c45f09d9369e3f694ec9b4b12942754da3a3b2464412e91169b1f19f43f68d8e9b4306cc30c4d9da41a46443ba920e9b37412c82b8389203136563b285a89b23193c4214d8fa78221526c5c7310e5a28ba6c4c6830cee1a0433e8d879a9227da6afc5bd1abd360e27984f50c46154a6c0d43d138135fe0f589c29afb07a44e64d7b8de60a2a6bcc46309d9062e00c802301c603ac2dd818a9aef0e246b8cd6f227e0b3488f4d6f856a0b048b94d6da95e0b9a6b4c65d0ba213d46a5c7f91a95358e8bd8ff305ea451251ac5ad031528c62798a35297628c20c5c4f309ee062a6afc4f309ea024c311854e9abb16d46ac4d5b9ef23e4c15d8f6a9ab3)) (q (ReplayFast.packedGroup 6 0x56e6a76869d1a7956de31293bea5131e14ad2442188424a24a8255b5805e35143d9921aab671a5416c94d48e7f0bf439f55b18fe20fc2ad7cee7264201040c455ad8ce21af43ee881491d30fe447454138a3a504aac5c4a7032a4c94ac581e2ab1356240f155ab90b64b6442b88170ebe1a7492855a9893a13aa366c81f089e1b324a8cc871183193c6da462b929625444b088c10c55561eac39558ab4f01ac12655a599ea20a49bc4a93a6423b9c0cc86250fda208c98f92d926f24bac25587b90f86243c35b868507e60a0454946b99082204440986b925f102160cb80851381036606c80e1004d568e0d081de92d713c44b54469904611a254ac77d1881237654a88dcab431fb442d559f86321af494e4c5d8ba2174c322864718b9567634f851698eb14fc2884c3f98ea21cc61f498d819e093c03486188a8b1514722420d931a0832acdc77b0f024842accc0e301660772423c84703da07ac5324847908e2ca2ac9c01b002a0272a92ca5f03d62c8a60fc775183d54163ca83708a3300c428c8076a9d71a3c106546187a2564a9e2c2570419239e46d88e7275708dc004829ca70b193c0f253478ea24a1c9e2530780fa4b3a722c69f0dfd36be36c81630bbd34de02f94489a6706540df8db1192704fc290c1cb03b9014e04986230ca6141c64985b900a6153c0ba852101ae4d1a698c1bb275606da697c2e317fd1a1e16086869a5705440b54d1f8d464d921dfc3bf243934562b285a898ef0074010811c823f0c9c0f386c3023e51843b48767190e19cc9284c759a5621e44358d36987f21dc4328d26942305640e7407d80fa024c4e081b70326284406d8dab03112846508809300fa06dc4e0819703264c1c3118dff028631d461f8285064613aa63ac0930c4653aca828015031130fe10882130311284603e8093285e36bc9548193032e39449078143029a16cc6bc8195033203bc61e8a1117ee21bc6998d1f1a2a34c469785cd038a207c8ef85592709283e507887310da31da61dc0cf049e1af42a94a11987621bc61f4a0f98ea21bc63d48b990da21945fd407d8126188c45c8daf00fa37fc9838d79141e27944f189fd13c250b44ff4a0f942221b45074cd593ca278c24489d88a33146410548b98126391445c95251ca120c68ab824b0d7a20c261ec86d182b21cc5f94ba581760ac245ccd79012605342d9814301de483c722942f138206dc983818d033205f40bd810109da110c61e88b9174a3054666c86d177130560e28eb5182a2e545b78b8f117a2e425d2cb71174a12345ce48b991723334682848d174922e6acc8cd519ce122445c559989262fdc5db88b9903e07148ef88b9122e522421e4c3d966a21b44398c3c974b2e945b88ba317522e740e288bcab2f12ec2755595851a0a1c0308250ab2749743db8d450cd20dc244cc68d0a5a01ec44c8500ab230bac110558f894e13aaac3d58703bd56360868b90a4a706543f69252ab17494c3019586ab131894ac3c1bf0376017c02080b8ab0b010cac1c6a1044d55feabf84eaab0302ec154557f894e21945cd557da6fa024441f8284a96317542e78188a797127c27551df838a064424481d4a39f208c64343ef8caa51d41f7883ca3670f1c8ef50d1802a04727a5d4b11e9528e605e93ca86eb09741ba439b8e260aba1c7c38f216a46cc1cd91ae871f0e3c8688389239d0e3e1c3838f218528ae1b283f921f1285650a8a2b147255ee1fc822d06ca43e269dc2031a75139e24f84e69a071fbc3f586851986340aabcc75126f555de3128812aaeb0b74154557380b60bec11b5571a12a42f41309070aadf40341cc90c2a96355bca5882c905963e7aa58d56f1f020b54a58556f85ae0b641668f7a9e9755bc7a58f4505b652c27a5c2d11e9555be84f8f4f059e4332ab6c6c72765106625e8419160d55ae3f383e0aad31c4c155556799ae1e22ab2c46525e9558e32a8823107955860ac8180aabf173c2e987dcaabb1fe4158871310a9556e30a81dcaa6f1d54a9b462b8c560752aacc19503c524c600b801505ba24c415755578a5a1402aaac37b06fa007433d82509337266c0e58db0aaa71fb49c555518e2a0ab2962c1a307e1343668888691a1930a678894fa96371bac36f925091c72c6c43888e2903330a440c5151894a4b1270fc13b1c3d37860e58de08cdb1c548a8450387c60c5c281866d056151463f39450a8ab066ca2a53bb8ff24eea938c7ed24e14dae9b5885aaa9f158438b554b8c3a552aaa6c3bd0f361f72aa5c7c524e92adeaa5886b10f22adaaa5caaf10d22aa2694c6e51029238e4718d289e970b4c7a555498fde205aaa3c6a1243d55162ea85d306fd550e694886f1a4534ae69588691a455336a668d2d10de349aa66c86929992c6e69588611a512c5658d88691629340e372881099db025c6814afb99da2bec1fe8b02a61f1afc3fe4e778b6639da681c623261d158e2468d028187158c06153d58ba24f529ecc75127b155063608766aa7f161c2c1855f0b8d54f60cc8cceaa7719dc34187daaa7316dc2bf5537821e16bca9ac55f0b4954ce2ea85d307054f662af93d8a563196c95855319926243c916552f925a25f257ac4a1094a2bd22fbc5f70b2954b62af85ab274d54ae3d5928eaa531fe4250885aa7a716d49e952858cae4a12a93c101028549e6305819724f1) (q (ReplayFast.packedGroup 6 0x1fee33d87fb143b0e041f845f5816248622cac6550c3a1f1495d41d595d62d74ac794e70b2a2bac5ae92af16b216545758b5d1b4a28840ea8b5524fa17d2474c1eb14b517d6ac78b1f143a17d46d292af16d223a45ad8b570f560ff4aaa93291d6a450c1839108943b17d4957845911d32da4ac792af143a13b22facaed1a7907562ca8aeb16ba4abc5ac859515d62d745778af309d611c46d2819115b21fb49bd8d3d2b7234fc3958b5516b627743dc8b57038a1d745b180fb282607549ee8b5f117617d4adb890911d22cea579d58f163d2bbe5758b5d2b1e539a575c59510ee21e45758cb70fda4c7c0f68c11095a2bccabb81f315dd2bce43c8ca9194a21dc65b84bd0f8e116464e836507ee111423391a495d7580c2ca8aeb15db27747884aeb8fda55dc574c1f315792b96932820a944328842cac59516d528865108ae516ca2ba495787d308b236945aa8b692b1e4abcb008a1d88862c7c5ac8b5b16ae0d941fe8eb5143a37ba574d60316b92b96ab18b6495b358145b44a218fda28846588b6494434dec395931f08e21fb496987c70f861ee43e28c9b196a288443c936f0eba2d746448cb3255e4f946518459181e329c0c881c5117a504c0f58caf195a29a431085b9102e58949de4a23a87e252a50ec2f522b528660189556940f1d1438b4595905a32042ca8af310da21c4609958f16b916564388b5d0fda32042ca88172832539a2cac87116ba21bc640961d15ca20342ca8ae915b2281c34e880d279a129c6038c11181a302c379930319ea2cec604879b1905281e3f6865d003e008c00c8a231432281c73282a91dae1bcc25394c3143a027c59d80731d592ba6a688b5c95b358746408ae503d216520d2c01f004a069473245958d3a20343d1887116ba21bc3f689d115de33d49e695a525123b5c37993030f761e6c7428471094e1cac22d87511676528c2ca8ad895cb21c45ae886f1902587496c8621283213ac23884a1194236bc4e88ae515d22b64b058aeb2b4a0714395875128262bb26d7d61d10e22d7464084eb094221bc96c941919421bcc4b98b3b03d2301c5038c0b251210149724ca1ac0e2bba64fc7ad02d24d841fd94089933506440b4c918c3a205a58dc7ed0c422c6c40b4c85a20a09b48744c83879a08b41fc83652c3243e2640d61d190221b45b44c8193ba1fb4abb87a310e22d74adc92530c4a369c9e684a12c4611c4aa989932c3e3b5c67a928916765864a51872b0ea21eec3cd859518163034b128c088b2b32046478c831942327c65180fb0a3a16548238daf129132066408c85192208b41fc9102990307140c8962519023264a098c94ac4b0d941fc91aaac4721bc5b356218b7216129e6c7ed2b424f3442b561f8fda5694a7655ab8fda56aab0ec8711b4a2d724c8c0471321586e8758fdd060e44826abc4fb1aad586632e845b22ae191c9bc5617864a116ab0ac04f0a25584e0f48b1ea52f0d940e2844d252d4c1e2de9306a6c7129c8a880a30c9e4d8a948d29107b55846125845b0fee32aab07c1e303c2185c3279416ac1b008c01281cf27a92bce579886d15e1582e573819115b122d6a51841a836322d40d852a186ca4a82b04cb6910ca2db2b03c1e9182158164398b66ac0721dc5b456018caa39eaaffc16916c94b4e3e292d2982707a460955fd80ae14b403b942b0dad54161c69504abf715e486a53658d3e4d92afcc0492bea0f04afc4079835a00b403c55f981d2038c2bd802103120604afbc61f244d286e41c883b143551860a89460a8cb194ca3254f98d5a53e248fc5d9006e247c43d55f587864b1aaf9c091246957c60888978a77f18843f893beabcb57949fb546580a25192af7c46310854d766da864f26b957b60858df6abd74cdc30c45918fe21894975821f102515c628e85590b2215c2af4c09102854b363f692ccabcf209449e55e592a6251c4dc542182164bf4a2789ab02854daea10936aabc7006c07248838fda220aaf0c739109d577e32a8650abbb18944cd55db902255dc36491889927065476f8c93254556ae25286252b5557661698f04a6df4dbc9bd55d78e1e15a29d8c6210fda4b6440b87cb0f7a2c6c9d855d58c42205aae9c1931e15574624787391042213aae7d0b921fe09548b6546b8af251aaae6c5990ed146ce35291b2ab97186429e81beaaaf1a34aab55c9801a00241e883710cd208e2ae3c1331bb14eae358870b06124eaaa7cc23729f21b42ae2c6530a0e15fa42ec4af022e2174325864f0b5218540f24421871a1082ae1c86114e1570604b89c0ab7f064c0b98f0aaa87044418e94309a4b550c43688731a494626713937302c601b47554d05a50e385223ec36507f60df48d2447788fa11dc6824c218712470260cc06117f9305e0ca81dc8903120460c8c2108ea305a60cc47308f630628c3d18723161dc48c454e1a4da0342753c12d02523a9a757c52d29c1352e32e8d4a934f065c4d3448188ee1202668c0a70252198e16c86950cc514ee163908280c714ec031852699933abc0998f1e9837334460d84891991550630c923f2a8149e60cc8195096142260c9927892ff1bf437d87f112fd0af68449405057a4482844d097219a0aec84446b98c3a195435c55bd81d2195c911520d90464832853d5bd071a0e8c85355bda16e0e5c8d255bb89f614d29d3c747274d) (ReplayFast.packedGroup 6 0x13ac27684a5078a048c651846f05c6050a826c1c513b140069618f0a9edf193c41e4e0b8b9a13ec705894112a615bc41785da9ed755940384a4f9042207c5274ef58d021a0c33e86771a913ab672b886b140a07cc4e68e85832a291249dc4fb2bca26e40d4893a9ccb171c8004daf895a4c7a051c7ed0145368e30e87f11cc9366e41a856e82fb1f3430f817c9b23412c6cd838b072a430a696c2832b0934563f8865f03423992675c6330c6a4ffa673c7070d2a1c8c93294de99cb339416582bf224533967be82b51edd1d0e31d8d908e831d043338742997732ec4714ce38ef61dcc8c94c7990e631e265dc8771975334e32a926b244e13cc3424ccb8caa489a663d17110064672660c80722ed32ee4368d2c996f01341e08220996b1a94aa64cb385ba0ed47344c5185ba57d2626c1371eb1312e43f84a316fe128c2538869170931260f88a68836306c49fb4b7982623ac25aac0b128ae5122574cb7716f213ec5be4a2d8312004c8684a299ef23d2415a8f6a8a63147427d855925c214c2513c3c31d1d21fe43f8c5092872e144328b8090ff13b4251887f12862dbc5138a5d1706118c51481f1157d28a62518b55144e297424f8b71032a18940df8d5515d201041108b3d07f2080c1a39094928711845c1487f894e128c51645fb8de61e222b8c51d0b9a13ec43f895f0bf6250c49b894d0ae1289e25384a3170a218451384a3157e13b45148c49144e128c25384710886277c5b783fb1896118c5c28b7300e21f9c434886506ca17bc5bf8b81120e165447e8917030a2df421c816920620ad41d64c4b89462e0a624c4a3094e13b42308a2f970628b64308b849453127c2518b70944f28a451384a3145a129c2518a27145233a4436927d19d528b6432886124fa339a514ca270946129caee8a2f10c249f45164a279452175c0ca849f0946314465086251e1606fc9128087153a289c6268d33189232d46254c499966312465acaef2b063a3c4084cb3ac4a2cf2626c0250311289e0ca81bf153a021c6638a271976313469983f915de45bc881958304c2368a628c4a31702128c2538865170928a625184a719663394514862510ca338a514c4a3196628a4669849f199606549bb81bb133634cc62892252c4a3302659c1951dbe127c25184a70cbe187c659899687bb0fe41ee4cb389e628bc95e94bb10c228b2657d443044d32b60488ca299533b2412f9072994f52fc82a4ca5994a41340d78eba994b06ac0d48ef0931b197c085941f2836329432481cd0c0a185c4c686790d860abc1984ca58216507c1958333039a4982651c28527d20a32650c1952be53276086897499371bcc3c848418f8a2102644c25722e12db63e095e696cf1fc49c44b618c9a15fa5afc015045117be0c783651de905f60be85ee96b7013c86a4aeb895e042caac49af935e032a510c19503be077408584b28ae314c40368570943758549a081b693bb518c963460d82da55b2297c4fb0a3a14ba2a6d4bb09e61652288c36514560f76852825522b50ece378854c83ab1754a14407180e228841ee862516ce2dac57581d516da2774435859516ba13b42888cc310760ecc9cb85bb0ac21bc42bf858501ba56721d9caeb144214443dc87a300e22d9c0ea8b6d10d62d741ee84eb08e213b422189dd0b2a2d9464d8b570c4a2d8430694ed1dae4e2c3648b5f167613ec2ed853500da06fc99081b7031a2d640b183b28c1b2d845ad8b570c4a185c3f88e2725524ddc5ac837d001e2d7c59d836507f21832288c3dd15d627745b38a210b2a2d94312957710224aec71393730d921bc432b816300da2d7c7558b6080e32d9c1ee8a210c4a326c57589dd16ae16545b28071270655dc408927525762cec3f586e50de22d641be865716b62d7c288836507f22d84306c4fb235101c63068b6715d628841ee862516d6277466187c325f21e8c2ca8b6514b6286c3a393510aca1c5c68a85ad0b6256045b08b5f19122cec3c480710d9256ea50dcb6715d62774510859503aa2db44358b5d14b60f743128c9b03d62c7c0ca8ad91e1606fc020818902b231dc0ee460d96ce2bac51083dd0c4a2dac4ee8cc30f864be43d1859516ca296c30986070c1a53b476b938b0d922d7c59d80712b7614d45b084f90cae15847698c810b0e149c0098a1a96cf07545b6886916cd153631294ed0c2620442a685550f8a1f0c9eb4c9b993607545ae886b16d9326e93e8aea99134e2c3798d030e921e222a2c655262215143e792269903195c91d4c13a21241c41cb90f89823064494b495d854e0cba481d071072a43e21d9c3f912a625744828903076655aa607c9a7013930360cc8c0b921e0fca1dfc79b077d30260cc81bf2b522a32603c197037d2dae3f786db102d2d8e24e8a8c95e70f0ca514aef95da45bc881825521752bb6576909b04ba41e2576c25704d243ba575cb6b03aa21845b64ae9a7164e0c37987ef1b6656521eec1d516da21841ee8b6a95b3128c27543dd87ba2ba45ae43df8caa52ec3e28811196213cc34f87ef27410f7655e81d516da13b493e83dd14420f7c1fd8b5687bf0f7c27584a32c250f7e221886916ce13ac23883de94430754b0443df96ae0f7c0b192672bfd0f7e5ad87e7031e0d9441083df16aa277448389090b2a245c4de81850872213c17b903087bb2d641ee93cb163d)))) (q (q (ReplayFast.packedGroup 6 0x3d4486d88bb026e430412e8c6e8e33117c23182dd05c20acc0e884bd04aa1c6424f887f06f60df4010924490ff21fc83391e5297e46fc47ac3d1170d21fe12a869510fe3cf47ca8f8b00720e841e881ab243623d420e487f84aa04dcad988c711da31ba38ccfa520be3ffc9038137006a56cc46588cd118e230c93788ed03ee034c1b081a90e324804786813f14dd0dd625e8c4b28620dd443f89551f52419c09b893f074247924aac255097a255409b89812b65255634a8255097a3cf47d280392436232c4898f9507420f5449cc1ab083921fe12a94310d6221fc49c86990eea56cc42e8f39079a0f5c1bd8f328d33095482e8f3b026e53541ab869911de41a496b925b046a0f5c824493984aa00e4103921b07421a547c9813706ae23bc47692d705323384004836c90ff1ac446288c724ba23b411a835706b20f3409b877506f63e241eb8fa286eb312c0e8893906ea21fc4aa8f4e90ff312c25e877510fe09747a48955826e24fe5b78a5f02160cca49cc4bd202e3d4409b88bb06ae097486048bb826e12f447888c303ee06ac8604375897a1ac445d900f202a3cac3ba813706ba23bc96b8375201922ee45d8775217e52fc1d2925b21b922ee25e887f04ba42fc25e887f04c2097c12e86b11e9204dc019835d11de23b496b829906da034c004856b0ada08ec1e6837b11760f5cae748bb9d8a42bca5690aa90ff1ac41ac885d11de23b41e692d705320dec670800100120db47a683d71e8d21761ac92b30469178e2f187dc8fd32cfc1168b868f2f1fa40f687968fd32ca40f98ab88fcb12bc3b0811726d518b63b08195095e045c42e81e50c264cd2315c62526e1163e0c48027032e265a2aed399260114d6049923c80bb01744f2445d894a56821e9c9ff10c2281202ec05d13fa362429a83d308ba563c2ae453587a627c429a858f0ab918a60ca941a8b1f357c4f68019004a008c00f94d112aa1f8cac78019004a008c00f895513b233542c780fb1b4a277a2c7c1910a3a477c31588bb0c524d1229ac3dd07a614d42aec865140914d6011801f0a69156e25393248a6b129c9b1811d2c1d13fe116833521bd13be4328c7887a70f4c216c87713d50f4e02e89fc862b16ec06f858282ff0c9c08e405d82fe28141e9805d139a563c21341a5803200940d28cbd030106963f6865d09e618742f5863910ae505c25081a4831b3644825838d072e55ba0bfcead13d606340bf89d9060f312c275418d80ba35f20bfc84900ba27c4340867d05de1ce43b6818d09de0c1c07793cb0e72123c1778683004a19f400f838313aa09443f395d1137e05fc18a829113a213fc87d8365085a274c22f911289ff0bc48b383d122e90c56340802305de0ac418a853522650c1e340802305de0ac434180250cfa007ca59838313aa094427f83072266439c29ac3d122810c1e18382f521e913be02e83699afa273a0c6c8490cfa1a04177876d13e201740c641fda30610b48b3418d884e1ce4247818d0cbe006401281a1093e368c8e981830356417a0c6c48f13c61f9cae889bd121217bc0c689e080bb01744e183d309de494c012868303fa0f341c1805d13e21a04011867d003e36241b48ad910fe094408e876d01ea13fc39c8a0489ff3fa47f783d11fa513be02e83dd9afe27621ecc4a509c90e7e672909921160ae47a6438f871e0e7c85343d39d5a27aa0fec05d0c4a3ab40fe89c9146e34540f58a0c83fb017431289f10d02174427a80230cfa007c0fe83d307b2352c6a687f11a2a12749c5811b05621db427785c707b913be04b86f71b050f7674b8d9f1c32362c1868a9887b327c400c8681004a008c33e801f138e0f645d481eb1416494c0ca84a318961d8cae0811d1b1639921ecc0190d020094011867d003e1bccaa981eb1416128c26043d380ba07f44f1862509e6006427b8683004a008c0cc8d4d0fe20fc4319838125da000c071938b0b0e171450f8e9486d3008c00f819515b204740f1405d9d5a27ac77a805d02fa07f633e8c0920f105f63128dff21362ea202ecead13d613ac77a8ead13d613cc00c80250046007c02e81fd06d2426c1e9817d1c210f4e00c8677044e27841e6867d003e093c012868307060d941e98a1707ba28aa1e9c0250d060f341c18625094a276c64189de86d3009434183cd070619f400f8a471496363c6d384a5197a1bdc1288a15146507f675689eb1dea27dc84d836880bb3ab44f5805d209a494c65083691409017675689eb00ba07f40488369804a1a0c1e68383003219dc4ed886113fe35e493e822500e234ec4f041fd8bae006401281b70312063693e886113fd017675689eb00ba28142eb8019004a06dc0c48d3d078a13b202ec9f11d5a27ac77a809313da175c0fe86c908e201740c68a45140907f600c802529da20442768e27078a062202ec51d079a19f400f8091049e01b42e6812509de006496e8533126e24e449f87e1128e1b64abb87a309da177c29a8443144e058c01d84ff1e163554308805d0c5a206c2c7960d0e5620ec9bc8a4e80bb24543f487e512ca07f421f843d0ab61574337836907a60f6444288eb21d241c402e82f5056a0d72604c6250fe23b9c6048c0d24e9426e312938b0c2e4dda83cc019004a008c00f89549b1f18942e884f5004619f433b801f1a7a369c9298d4b1b1e1bf4411809126fa) (q (ReplayFast.packedGroup 6 0xa6461a82a9003e04542ab4367801a00541b3436d816a0d9e56c82a8861f195c23740ad816a02b40194301a0123cac80a82d300e10a6600a80230176155a11dc223044219cc5514231ab020aa40e681e0841f3cd479f838d1e65054634a94de8227161c2e040fd81fa13aa047c623011e06e207ec00d1896128c24f82ab2b020aa454786730cfe005401081cd016a0e0c0ee8195015a00cc628822908c203f4089807081fb04a407e90f2825304a488d83031fa104a617e82fb2005044e08982d302520bf417d8f2882533d8c1818f1c822703f480d90e921ee06ac4178ad481fb044c1889175207e459c07e91a282273ebc7ed8fd91fc603f60d5815107a2200c21040ad80e202a605482cd05b23d547c183111e3d02a605490f3233e0c447f040a985963d8417e8fa8806700cc05680a900e102b683690a106223eea054c2d31e820bf47a84033a13e41f417d8fc6801b0b7422f80a902de02b4006812900661dac00d80150042008c0e6898506f6155c0ee8c4b0226181430b8195050e205c07e8b4f041e0bec7df88071f89083e84a8807213903f6116957103560974a608af88067117c16e82e10566074425e82ef0542128c6fb9431041e00cc7a2825d1e9100ce01980fd1f7609747df420f86f6083c01980fd1f763f0c7de813707ae278c5308b412896050a107cf4d1e8a3d1c1808f1a8253003405680a908be0b7417082b302de04a418f8c4b093e044c3b5828700420dec3f483950742255417d8fe4825300e40b781d1097a50c40f081e3039a06540d0876b06f60bbc094820f04623df44b28f7684630954098835711de498c96b921b0cc255ca107cf271e420f5c1ca8af903563c8a094c03901fa04a412a813706ae23bc93195b329e20e547f341299fbe25947ec40fd8252029c02d80cb01fa229c44d400d815a02a422f846305ba0b84159837502de074425e800d1e823edc09b80330462228446181f7035641c2006c16f001a50c40f181a106f6178c0f181a1032a00e41078ac10356441c6688fcc841f3d647ae8f5703560f3c57c400d82de0a3c2218471063e129c24f81130ed60a1c01081cd06f607742f186050c2e065440b820f001a3d647af880715fd003609b800d167e09a4883420f99e633bc42f8cf0815b02a422f82dd05c20acc107901b015a4012107c16f097a083c18f8c4b093e044c3b5802106f60a6417d8fad1f663ec411d8fb4853340248179031207608ee1e8838911ed083e0fd816f03a212f4a1881e103c607340d0876b06f60bbc14c8f31201240f47d79035205e00d434a8129014e016c1eb80fd115222ac93192d7124a083c11d849b06ce19ac0084299897a0a648078f2b1f5a402c09b80a700b60f5c07e88a925ae08cc12e900c8533095414c8f391e663c64180c3d70262016ca8783568533095409b803506ae23bc931921b2b66198434c416f86424932089c6b70e220c7c253876b0eda322c00a8023039a044c3c2945503b902b617082b3097a3cb480f8137006a1a5480e82690f024cca054c45f08c60b7417082b3097a0c3c1ba80a920424014796901f0eea04dc01a8695266609a480e40a985660b8416e846308be0c3c1ba84bd015241f483f8f410eea04dc0568c4b0946127c18190711f6e06ac05d82b102de2b043408a5f172a06dc649878c82df0e2c1d2906f08b24202056c033026e1dd40e8943120ea0c041ae88ed11e20a64461823106da034c0fb8fb7014a15b40d490771d8213cc02294c881530b840548f63015a0e847ac40ad85c23d843ba82b3097a24a446388ed015a3d74180835d06b209a462640ad85c23d84383877505661a5449488cf11121c8c465891308be118c25e8c4b09460c0c7ac8f1d04d206ac41780bb08463d9415887ff203102a622f81370152446c0568a5f02de129c6258b9b06061ce4ac68fd082df446c88a8301127d02b61d09106815304dc22f846305ba0acc14784430e3211c424f800d07560e842f184592211003601c892917122e6433188cb103e003405480ad116610fc0b7891b0b9a259a38cc1370072117c16e82b3286221fc1bd85e312522e2449f8663170e232c0068487116643fc0d5816a8bc70e844814375a0da3d548798035203643a41d081ab12522e6456088cb032a35540dd88b3172e187c0b887d90f4e43da187c45f08c60b84159865f06ea1c6418784a71896128c24f866d117636b48188f31207e40f43b98257006a0c4438386951be6486c7d7856d119e02ec0ec903711120ac439186730cfe1c4c41786510bc6410245dc8bb11ea25561ca83ab0742456c22c917691eb2e6c5c3872f045a2e5459f87890de623464328b96917745d41d0887d973221845cd430f8e320dd422f9431061e40fc8c5887f22ea0e841ea8b86861f50c438c837508be0b7417082b3097a21fc1bd88bb061e45b48af83a111e90c3e187887d1ef20e841ea82570356234420e487d92aa231492e887d22b625961eb8395170d25564aa825722e6456c1ca892892ab00e410395b3297d22ee81a90311e6240bc43e8257006a0e2446988c7040d1c661ba845f05ba428480487192862426484a83d510fe0deca608b8690ff068490b471988be0b7462584a3093e0c4484a8fbb01760ac433f837d2126530447a437588be0b7417082b303a212f41ba82ef05f60be417e8719202e) (ReplayFast.packedGroup 6 0xd4700826901a204cc70682c90d1e0824466926f040217442ea8d6b05ca04dc4888a5b01960294a2542f9825a146211cce250c1217f470d8815100a2d3a0aacda91c6e53d2099c0d10016379c700826909b604cc6b582cb026e53c446388ed06c2055411c87831c3505567008d6b059604dc13484db01a253c446388ed06ae0bbc46688971196244c01a800b1bce351c0d78155083a01d435e83cd00aa0942099ce0109b609a4099860b0bfa0d8c6a381bf035e04e41038adb08be0be459d42079a8e00bc700826901a23874a8c82cd119a081c44b805500e9081e1348201040e232c463891311da10741ab83cd05de328a1b1ce0109b609a409980d10016379c0308c1b1b1a04c426383630502386c3478209118e23b43c1836086c717442ea8b3b08be394453f42f9859a387216ac5290a5a384c9ca8e1680ef015c0978076847338046b582cb04020a041748b3a82ab386c7008d6b04020a341748910826704cc6d481ab026638dc0aa42359c3618242fe8e25102a201462d415581a22b020a9c2e900e104ce2e781850c1617f42ea8189008206fa068c5d3070a0e841c48da923b23812027c0472961002e115800b070a13541b8400b87aa002c1e88e050ba60f34610400b801635ac33088c524ba0be412b822b04020344099804f1a8e01646a282330d6238840a98d8d05f638020a9c1531c02351c32482851c2e4aac2cc87850ed236d409c8a7c82a704f470b404f9c02054c119805b009d054e17d804e82670bbc11a82330d62016c71083291b19034670d86ad2656351402d8d47009f306c6c6400b8cc2013c709803d119a49bc4658c4f122622cc46287b724ba0be412b82010266002c16a80d11c0a05541e685cf09a6054c20e8da9034e010450641558402095c17c8661118a49743db88cd24de013c709803d0266232c4598c4f00160b5406895331c09054e269893881a30f4411586090c160d8c1f981531b520104ae485cf0baa03445a08ba70306025c27d8ba082a7110c2ea816307962e1a005ce0d0016389412c8e0502a636a40d58d2a82a701041e294b08017383423885cb0a2636a43348e0507a254143ca836f02a6002c0aa82390d6a1acc446891b087e207c3d846698ba617541db83808a2706ac2ec817084b3174c2ea83b9070104ce330804f1c2600f4466889704ae04cc6a3404f919a225c2898d6b009e233c4b782570b9e385c12c8d47296e150470d938f0d5a389470e88050da21dfc7004259806a095c099c0592b8d013e022804f1a8e36a402c813304b1144e467896f04ae385c02585cf2bf615e470d829f0a261ab47128529100a1b52330c25707aa0824263ce1d059a380217cc2f907ab1a5470e42f985f2235c48988d3118e1824305822b07ea0dc470783d504ae173c2ea93c5005200e46d484c7083a069c0c142f98c12182c11583f506e2383c1ea82570b9e0be43db88c50cd24cac11c8e1b0cc24f1401e802f1c2652dc6a3466984ae173c0008059278a53ac6a3869b1c3652dc7094371870a0e24aa28e0485f3383c1ea825706e20be411a43719c1e0f5412b8669185238141b8800b183930a6304860b04560fd4a994c218baa0e0a60ec23305f30be47004c1b807e17442ea80b1299130362fe8e9a84b3096401783a1035a21349e24b638ca6161257fc705055d2a9615b8f9e95470acc16882bb1eda20fc79742c385862a8c7b382c51ef52a8e16d82c722410b0e7c0912905864602550d4cf1ab60ae489f4a99a99e45ca527ca4f05960b4c15c908e949f292c7a782b51ee5292e15d82cd1e85291e16582d31bb929161d18c20946f19c4339876494671ffc5194a35803e008c08c4a3390ca32ea25bc4b1275e12da515cbf70f5a2faa514c19907e5287e35895b4942f48dc2584a15841610ac8f84a0d82b6060a505c1f303ea2942503ce3d1efd27c651489f1212a0ae484349f185960afc88f49ed93da466c3be919e93db1dcc3bb919882ff02c409e859900ca05fa4eac6890d560a5c9a786d293a7120460d4899806222624e8c8f71a3119ae01e866a885300ac21449cf9056281a4e4c8f71851271e3f695b88d0f1a5434344d58baa1352057c2bb015d26fe4988cb2930b04f4a3549818aca4e9a498c3b51261259618f876a927f365402e40c181824fd2494c0c12aa124966ac805c9207357402e48f7946a017247ac319253a19e4a7148f19bfe526226ac60b09a922ee06f82ec890b195ca9c40ab890a02aa455c04d030105b69fd825100d205b2454c6bd05022d8c47048a78fde1af4a7648a18ce219ec3f786e119221f723f4c46117351e9e01f93a88e3300fc05a8c448d331334550466b8d364ee410546638966312c25d45e3864e53ca215c695243502be17a80af0855126e1dc815f24b5108e552923e884307c453743d795a207c45354367a8de2b02138c10b2b01096e12e8115a17e0b4c7a4400d822a18ec00681e12986077a07ec0fd04b648e413b82751da9096e07e8ecf21d209e488240fd81fa096c12f82611ded096e07e8ee104ce45c207ec25d04ca098c77440ad81fa02b4ab8825d04ca427207ec0fd190a09a413890f081fb41c4836827720f502b612a825b1911003607e8253001a312c251958105522a3c60e80ac822b003492f865f06ce045425195692b020aa40e6865106eb182c0ee4115a862))) (q (ReplayFast.packedGroup 6 0x42a2334c85109d519864118b988a27208c289887117311746363816c8a2721c428945cb8d82149a2a9c04d2b0515068ec81ba8a27208c28c84bd08d620a45dc854106fa2eb41fb85128a83230441181ed166d14662228bb8889311245c4451386ca4692269c31d2b01134618c9580898f1a7c63a442586060d6a20ec4dd16890f5634983938eea1c1c2b6872486e30874038436f8d860c6c546436385da01c21abc31f05ba2a3a17fc01b0ed50b96095877f1be10b262e985d1278d0a6e14380ad167508e626e933284130bac03841878d561a2c13b880506a905563618392819709f4546402d842201c2005c5cf001636fc0aa802d0196239469694b705c60f0c1e083b51c2635ac70e8e251c1236a47028697123d032e0058dbf02aa00b41048e250472032c7098e1b1c02173c30485fd1c12205413b8805030e0f046d485d914d231cc04881ab1625061e0058dbf02aa08247128e1b1c1220142fe8609102a061c6b580cb1c26191431a8e1d0b0e08d42b68e05071a33fa104c5d30b9e18242fe86a50786082211cc1871ad604dc7004209902e1f6a0c3c02d1c02306c6c682090262061a104c00b1b7e00b4021815505c657d471280cb1c26386c2e786090bfa013c6d48e09102a17641d288051a01061e0058dbf005a010c0aa82e32bea38940658e130b9e0f046d485d914d2050470b40cb801636fc01685cf24fe150470b402d9c12351c0aa800b1b7e182c2fe81871b5206f40d6802d1c36082411c8d6b00920b8c1b880cb2bea2bf41d28e24847300b470d8d47001636fc0aa81871b5206b42fe860b037a38042e78607026a08e4353927f0aaa16dc2dc8e1d0efe294a11cce011a8e04d40168e1b001636fc0aa81871b5206b413a8e13113215b470e4209805a386c6a3800b1b7e05540c38da9035a17f430581bd1c0209d42e786090786389440a880516262b842ec82111c262bc493f83711ad60b4c70e402d9a8e002c6df8155030e36a40d685fd0c1606f470082750c8a173c31a802d1ad6082413f8adf04720f0c71285d91c261a9c93f853f0b0908e66b5800b1b7e191431a92cb1c26161c70e856d15b9061e2e785d50c1617f402683c1030d08266f380590056380409a8275035a01d44478209046a38141c59460846b174c2ea83808413380413a8155001636fc1c283b528c23812016c00b1b7e1a846a38e0104ea0554304860b0bfa01241718d2f045220fc13f8385076a36a40de8de707e6381401681ad28c201641e8888f121a2b9c03a834b0839055611c84ed02aa08d47068e01001636fc32386351c3a0b4470484d116ba08444218e010ba21754635827704ba09d470d8de71a8e018460d8e511b1a082455642399c1a20cc70e415585920b947008e0902aa08e412e8de71152138a11cc2c90b9e0554a5b8e131c120bfc17282351c1a002c6df86090c160a6c6d48b4b0bb238941de8e051686109411c8e0e8537002c6df82c905fe38240aa82e5046a182430583bb1c0a138c11cc8a91bce0fcc14d41559c120bfc0058dbf046a380470d827702aa0f1c11c41559c02382470d827702aa0bfe1648e011c1a35ac1678235001636fc30485fd042209f41418e091c360bfc1de8e25102a20145b442ff9bce3824304860b1c0a0fcc1e88b58859308d40058dbf0c1617f417f821706ae06fc16442ff9ad6351c7008e0d059e0bac17f43579a8e380470482751c1a35ac1678235001636fc30585fd1b5206f40d6943685ff380459d82751c110b967068d6b1c020b3c70484d105d62d7216ac60b0bfa06fa11ac5d30baa0e0416a82351c123814706800b1b7e1824305838707e60d5c6a3804304fa564211ace051c1a002c6df86090c1601241b78e0907e60e1c11a827f2b0508d670084d1001636fc02483d504690b562e985d50702381470682e50ba617541c08e0506c635ac704836f1a8e002c6df80491c0209d416a958305fd0b567068e0109a20dbc6a3800b1b7e387416883d504fe379c1e8813905a90f566a38e01001636fc70e82d10c8e18d470d80cb06e233dc64a95ef042a557c67e88351c490dc62e786070bfa154c2aa85790d4d0dbe7008e0d001636fc70e82d1009234b460d8e1b1b1a1dfc1728e0909a209dc11a827d1bce1ab417d83d110b908d67008e1b04ee002c6df8e8f04690d8e2e985d507023814706800b1b7e03141b18d470086564413e8de71c120f441c38b8686c7174c2ea83811c0a3834172835780da002c6df860b0bfa38241ab8da9037a06b456043578b9e175430585fd009a061e0df818685ff386c036800b1b7e181c2fe92cb1c26154c2968c5685cb0e1c70442d5801636fc2e785d50c1617f41c38c8f153e084c9bb818715f206b46d442c98b9e17540c1420782820ba2099c2fd29f9002e0058e0881a31a7c2a740cb8b9e0b52052ca3311c5002e100800b1bce03440998e0d1c0213441648269014a032c46588c7122623b4172835705de0d8c6c682ff1c1e0b9c5ae8b3b1152351c0d7820686c71af47068e0109a2248494e83cd050210740d78d4685cb38041048d8d027204dc6a38c1b1ad50826092812b025e35ac6a38e17007e0184140830a8197380413481331c1a0b2406883d50411029670082690266383416484d101a2080470d868f0412231c4768e1d05ce1dfc59d8361051a04c46c68c1b1ad6) (q (ReplayFast.packedGroup 6 0xe6c41e4cf3904a4c9c1cd4cf18ac24d62677d00906024054a4d82bb200d33966728cef20620e548ad4cef87420e248174ce5a12a53048044cd58042005c0714cd1802a521a65dc38d1b8d32ce0208180992b0b4c7154c0f846a303a614c28f056a30a2648c6db1985323e08a909499130b4c85f4c858742410416690689907200c63c83ab20620b3482a4c79a12a430485f82d305763d24a4d908698eb21945f54c738ce619d499382ae98df475482783ab217131ae350883e98b70f7c0c24c578f721f0c379956698a31a9496a4c4f802a488c9638a4e9857497c15582a9185e02fc6154697989e1a5c8224c4f87120e2c8074c4d84fe3bb2622c043044130d631292748c830df41bd867f00420aba319c6330c8220f2616c201227e0e841c48ba1121e5212615c5cf0ca130a661083a12046309e160903c984335bc88f4c1da12a370c8048dc52982303e24d8650974340ac81182cd200d2d8e81890550576409a5accde915e1154635e8a8d0aa129f63f695d48aa3066499089c10e010fb61f686c314f91436286855096771fe40d083f516274d742f181e289df13bc5a74afd804252a2573d1b31a5a20424e2c67b138929f6125824d0ff24b12539cae714fa29ca3cac79525c52be632f86250c5653b46aa8195008252c4ae58c0e90ff05dc5a847fba86206840f1887f0ff64a72578c7ed034a215a573c1eb14b116e62dc858295c32b84137827521392b868b8826b21792b7e0ca9589264905de58e817710da2d3a0bbc17716812b7622f83d8887b1b3438d8915136220da0bbca9f168613b40bb886f169905de22194f702ee276c4c98aac82ef12240e2881f167e0d940f4843d1576246c45f91df02ee2ab64308b5282ef276c3f681a52b564e6c0bb4a9f83da2d1253ec1eb163928e632993ac946b0244abe82850d420a2a519c31501be16ec45d82eb24fe19b45b14a2d86fa11643ce9576828b31dc51640458c9a18ec06e85af021a160402281449457157c97b4a1d9e22248a506d491036d06e60ca81b8857f293c84f9129057e3e024f1c60d07e5274ea3c947f031111de23b8c2708e630b22b1cda50555124e9199144890312044e98563090e124c61545638ac6308a4eccb41082e2eaa4dad223151526ae3048a38927324e44d591690712428a4d5c3a3071a424a4b3cf77071a3e1249cd177212a0e5c8ad49238c421fb498b491f834212a49c049138c1248fc92c491199be2042486c62525d90c86190805f0b3204fc08e4901877a3a3a47fc693006e140208ec0bb0239238e34782732435235e0d4807491832efc0f98aca9133197432d8768911f1ee43d045858cae161242ec653256120d630e86189067210c32b80e48ec701743b394470ec5206e15d812f0faf0bd4057929506b51ede17382bd00e1041e414882b1e2e041a3cac8290ff23b2ca9486c3049a00740d18a1c81a3034438046d5905220ac78781068d834ea400994488cc31bccaca458d80264d6a2adc487045a4a4224bc0df0b0907f600a934a83c313d402e8903146a1d442d441a583fa06940f08ac5092e144e4378bb4892f2794414886d176e33d46d341e183c207f4414864f0c96125c289837d0cc2156c3db86d50d8216344368baa8b1b1134325881b06ca21b459a8bf1038a122421e81eb123629b445f91df01de3a2c5f180fb170212943a991b51c9616344b346d589ea01744fb89d927a635fa360c6251b4e20a441595ab19be33d45bf8b4d19062ea2334c1eb14c119860fe81a508fa06940fe886d15a627344148cf50f1219a40f04513a9a2078224bc1fd0daa069456081fd13c220a46d38cf50f2911f64378ad083c3144c0fe86610a26069456389eb105218943db8bc519ea4dfa0d2c6c103fa144c0d28bb1089a208c23581a71052193c3cb8db508fa2e7a0d2c1a503d2563c59341a5a9a21edc36081fd1b4a125c0d3882906fa1f5c253883307f60d9464f81a503e220d45bf81e114b920d624391a6834b06944f94833892e2ea44f181e103e229823ebc7d7193e07a459247d78fda069c41487a9034a18740f48b3319ea205a3dbc86f03f91ec60f48b328f5307a459846c183fa1b043cac86f17291b0624b8513171607a459189e128de0786414927111820df425395a11e1e20ac411864f28da0784a0c84e9174a4b3423780db26d11a8e0b48bc2892f07f428984970cc321b45e344978f2a07f443681a70c9e125c1fd8bab1b6a522a24bc66103fa2edc22686c1034e20a4411864f0c96206c31c8bab03d22cd425387a90f464c743eb8d070d461a740ef94310c0a067c491816303024fcca2789ab120223fc2c3943d116e26d45ec8bcf26ce20dc0f88073169e1c7c536849700e11ea60d3864f0c72077ca18860528b11b060d381fd1052208c0c287d90d820df43ca87a91756522451583fb235d1ea63d48415088246bc5d3836517651e560fe86d590da2e5a360c1fd10da198632781e91b6a2cd2220c41502d21eac82b41fd904607f428986c083fb208c0fe8ad50a262f24253837683fb208c4ff8bb90a262f2433088291056193c40d855b166e1b5423884a110a212941be8bad170607f45fb8da70c4a337c6418b5083fb0d940e28eb5282237ac4838443122e110418682f503f91b5628988230d8313ac5e446b586ca0ff48d346b38d3e1a7491346978742) (ReplayFast.packedGroup 6 0x13567208c85074a132e69d9008834713b4275849f08c6539c005849d1646068c4c884cb2915068e0d184ed09d6127c23194e700161274591927d2a96061426a89908d3f00fc07544d5990a26047208141074a33bc3c641a389da13ac24f846329ce002c24e8b2324fa26444c08141007e1e4445484cb29161fc49f6809f003a068c92d83f28997104c20a8aba84830bec871410389da13ac24f849d0206340c159824109a64abc34f8123003a3afc03281a3130204f43c8878d0d6e13543b687f10cfe132a34fc0b11301135668184eb093e12740818c7f0566090426992af130204f4159879113021adc99f876d061e1584339867f1c7249acae287da820713ac68182b30482134c24f85b5020613b426a800b28ce1e344c086e50d3a1a7c395948b1c8232045458c8295f321945b744d58b6a196c2758d030566090426984ed0016135457c818b267e0c3c2af89910f1a52e43a388d125f217a46078ce5290a30b41c58cee91a323440c24af99a0613ac15982411543134c4c044d59a0613ac159824109a62be42758d030566134c12085b509da002c5508103093e005c0e78019029a037402384d4990b0e8c64244d58cb60acc4c894670f1a1adc2f192f909aa02f441d8e41074a0e8c6774aa181120a140a683e3008e090e6728991290a30b41c58d3a8483127424f92af09da11846a282410b6a090c96a94710451090e3509466848331fc11486a11a8a1e243c8813f05160904121812315421db26a2ceed04461e24a3386710ce61db2681c4eb1af2127ca734cbf8b9e577a3d4c7a9159d2e464518221171b010c0a14b6f9b2a2ce2591cc05055256040a48143003600542de809e93c316d42d149bb8b7a4b3a4c8cd45197d234697c83ee8fd318946ff8c088e0722a41f941d78c4a2dac6618d032aed05f60da94b11b41002e381846113221c0c0eb84611646002c424846303d22b04a928323170e1f9c4328b9709d605f425d4323a9ca13ac24e84d3151e301415587892bd219e46048e3880171c0c230899100161c0c0eb84611646549446895a908c22e1c3f3817d88c22e1c0c889e108c607a456084eb0c4a14ec2ca8b6b167e0d9c5c9817d15de0c8c746824e82fb16ec2de85b5171e2e342b88b9080171c0c6bf81d708c22c8c24881c51042110c5b78291087e002c48d8917117e26ec3f483cd1b52380ca928869172a05f40f4886515822e5c0cc87f11812189496d417d8ede05f26d4c33b066a0ce459f8a5f02fb07a4560817d11a126464348b948fd32dbc59184911042212425d8b870fce477c427830322451c0e23184610fd236945b787030067369427592af09a6158c5478c0505522d7c33c801b04a200ca381cd7f08c21fa46d28b6f05224abc0eb8b230016264438184610ba254924c8cb6f170e02a459f45d189d6369495788230cba118c230937d012228d49b98dbd195617440f381550c3e2644af44c21866a523486f82571841368e00e8013031102a6b0884fe806702a40194d9f8c4a49d40cc8ee7121e56c26cac1e915ad36468ad90a5059a46b268cc1110aad32fe610909498b357b44c6810b2995313e023804903192a4610183492129293e30f89dc8cc319442d8ccd114210d9e1108cb7298d0afe92c881283af1184ac781d711a22e6a0ebc4610b620f7c0c2846303ae0afc00684eb0946127c6c78b5f1522067c65142bf83ae11842d883df1afe13ac6258291030a2b040d4c2bf035206ac76c42bf9d6e06bc81341d788c216c41ef818508c6075c006806109d6128c24f8cbf0555075e6bf85b10cbe118c23084eb1996312c148800b0cc24b0c0eb883b10724f5452782bf06ce05048934a4f8cbe313c527803f266d198623085b107be06142758c4b1afe0a44330911f204606ac560466189d6312c2308463199635fc1488a4f1462050433082cd211928c601f87a72b3119860a091528b63563c6bf846308c206546c884eb1896128c1488d8f1736355431580410c4a065451881890a4218ac31284eb1896127c51884a31996198454e85b11a3213fc4348c588b6318ac2d88af98276260652782be8b6318ac02f8d550082062401284eb094605145fe8af90b6226046814661999618944348b9516d61982518c7ff0bae19543e28cb1146220443f786b327413646230957f172d363e15495811b1b02fc0ee4d8ba57e2bba6c1c13b03b935fe2308b889997010c47292c71021277632a925513ba332a2f8c6550be135f6169911c9ae335c48139143073244b26b8cd71205a0e2c89a4d71874a0e348124d6f871a357a6b5d02b1acf408c1698f2e9abf44ac7ba82d322b10a3e1478a9907163e2415d8f769abb357415c82c72079357679882bb1e75356e96a8cd5258131ce41f867523b12d7e15582a9154319cc5af493198e624c41144a9995422a6229dcc5727050afe15f8d5b05b214ea6adcf4505823d9a6acd1731ae20b6495c82a89a8b35c46a24d479bbe0aec6e04d2f921e34ba6a2d087057642fa69dcba105764052697d1d902b61e7ca3d8655107930b615a8d71059a0e8c61691589a3321a45d44cff88c220ec32a8cd1031933f667e8cff1acd345616694bf1a0f3a846534d01859a3e241c48f9299ff33fc1668e530712398a67fce2d071238a267eca8719fa377c1698dc499fb0e2416c8e5299ef06340c281fd0caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26044c89485031630b4023947b267e0e3412c8595065e390405686b70f9e1bfa468c0bb24fa118c13884eb076601c42b18323001623444c08991031630b4545804f1a5e51ec67f94850c3e397c1c68db11c8212ec41c819907e6183c91148d18ac649f4029846304e20ecc03884eb151e0aac1548c050f1238e466885d1295a52ea191c8d1136a260419185a0936b30b416d947b0492093430f89e102824e92468c49d064a0c5c3c4898105b61cd22b1c0bb24fa118c13883b300e213ac0488a35051a1af437485d1031630b4545947b0ac64be405a80b7064a1c5c1f745d19542050a2b1cc2d05b651ec9398250876702ec275827108c649f4635883f06ce013491087910f1219c451a94b10b6a0a6e19285d10ed909c623183b30f1209c414d44939e8e424c16990b08537124c1d9878911a202ec231927d26fa0d9c27581b72c2e05044c0829a8927234405d937d08c649f4191836709250ece46880bb26fa118c93e8eed07660c8c249c1b702822d5a1d9c0bb24fa118c9be8eed11a21e142da805d00a626d40058563076606346fe89b5001649f4231937d1dda20e441d84eb036e38dc7138cfd1926124c65584bb054e38e4ae992a2876702ec93e846326fa3bb44da83b30ac7190422c8563130126d6231807091a302ec9be846300a61e444f08c1d11a2040c37f867524fa118c77684eb036e389c45489b503320fcc1c08c2d16af260403849b588c63bb4038837d0765234693e84631dda3b9c51680710767090c00541038cae1bfc722869d2875014e05d8093036e02ec907810324fa0374029818903264aa212ccb4306ca2d02081c0bb0b7a0ecc98380bb9af201c412c80bb0206260226ad48128f9040e08184ed08c213542b1800b04b202ec147ce41051e521226ac4ed0016096423080bb02061164a4284d513220e2c61445a1984a2a740a1456386fa0dec4128021002e17a407544d589da20ec41c818b08c2061492785e728ea16ec2bf89e10ac22342147c38d1321096627684610176040c92a924b09aa09647768cb7272e509c147455d9f560e647c4425989da118492a940709aa040c92580bb04b2010c02694b5051f01c4005828f1aba35aa147ca9903560a3c71d8acb1592157427d94bb159d0a3e54c838b051e3da22aecac307fa2b4a12cc4ed08c21354081924b017608a496386710ce619d433b86a10f121e4448885b504b2563ca91855d030a158a12cc78904b21db22b1d4e7001635c415c828f1ab91576a73855d198e522a2aecc711531135627684610206012445192d50d421e243c89397028203ac00d84eb02aa544a263d2c708350b6e009801b01d50b5e8a583031fad0b4601895fc858b13dc26a42bd89ea13dc2d0805c856f0af416b82c5056e0b4484742c5a13e0b1484142d7857a501416b8e6a859f131c1678f7905a23e4a167c2db059e45ca263d16b1f1e0b4c8e544c189ea13dc02e85b513690db605a839b108509c6547831f09d5096656c8258817709c46bc8c2b159602ec413871118f21e242de85b50d922b24566836d0836210c3d186550a5e2b3a1b6c271017631e42de87110f121c544138d7918561184263865506da49ac15487c51b4a1302263cac502062b0c6bc8b5706ca11843208c2b159616d456685bd159214743648acf098e157429784fb074a46a205dcd7918f2268c13885bd0ac62734157801b002a02ec0a1809f055614ec2604c799af230ac3c68cdb0292052c34fc0b50d3d30ae2dd925f0f1a527494249b58b42336c3aa89290b45162618f84e484e313b46bc84eb09a609c41ab878d0f1216ec4728db9028509c66bc8b57020609c420a83fb08222eac5a086f30b1109c66bc846116ae040c3208c1d0b7601c427584d31b2209c41b289b5185642540f48d5915b22c9a615c2cd1f7e31e40f4830318962c9a4dad0bf185645ca138cd7908c22d5c0818641183a16ec03889b504e242fc615cca70596493c7c949b5a12a07a46ac8ad9164909c66bc846116ae040c3208cf7183a16ec41d883900e20b341698dcd1b963d24a4a89b503d21e241388b2496af11840058b568b131e242c48286983b1e3466d949b02910db600a80bf03fa3034a8442719af2040c138800d11c20db40a14b2383d22c7257cc39d0f192a961ce876a93c31e3435b879089ab13d44f0805c898350d4569439d8eaa017466b43918f8e4faa1c3c391070e40c21c8c391070f0e1c1ce838b22b90e1e8198387205d0b0e0a3816f0f19068e16181a309820ae455244c1834645241678f7283470b4416982bb1ed9040e95784eb093a49f408184ed08c6068c5c884c10112239411487910f1219c433985b50ed913060a581430b6a4b5433886730d4213020d1c4ed08c613ac24f81a329cd096657c948a834713b400581a309d6118c93e849d04b24ca460282a9151e55a467b8cfd19fe1e243798c2a84b3068c27584ed08c649f4081849f1302062c12c818503fa493c6978a11009e011c32a899d0b764e5c0a5878d0dd21b7445488d107e6183c91f425988c626040c58991001630a426a83a1071620ec41c948504b20f8c24d879b050a0a1c0a086e90dba1e34342870f247e351c60e41a389d613b4231927d0206127424f8b2329ce002c0d1814b028616ec927899109aa30a41c5948524b630b6010801701d530a65d08c290995) (ReplayFast.packedGroup 6 0x1d143a8805d0d0938269bd87450e9655e402e8cc29c0b12249504e038c46572a700c67b2b591ae63e286b892ab0e144aa4c11903e30426fec611211137de492945e931b57b44c64df584c651826f9c2e32bf137c63f994dc9bd712bc0834d478cee1a0c6a34de9832a4e8a63cc4f509ee31e2083c10725191f263f687c90f9a1eec7878c849bcf461c3c1877b240937768ea90b9072e469a694c05d0b6a0af23e4c61d0f9234a224bc5bb092d373695195269b8f3c549c14dbf86361db208bc11724b536a63a893788acf1bdc306418b8ace062a6d0cd4d132d367ea5787b69b2b168c02e4d8d8c3a1f1496c4d7f8c0a07726b5c05d02011486290818a9ad313748e14d59a4b253fa08bc60d022e48ba6a3c39d09ee4f8c02e407b8dae50ac03d4d438de2509a69dce2b22ae43a24f1c1950cbe18946d889e303964ff2697c01b04a1340e67483f299ef195c9d0494f832e01fc0df48158286253c044944b266e1482088c63b022207722a8c3f3102a0a042a84ce98c321b1cad349e3832a18943f88cff1dce56bc98485d502b6278a254c4a92b45087e409821f102d12fe43c8871097d324637a9426990f06946434c8188ca084417382ed1ada02d44198679002609446404c538ce21ba4aca4a9b8a3a4c02542ca8506820d3c6294a8595360cf45424c77855a00541124c758ff212b46a14c49895e1f94a18805d1a31216e42d88590c2e4e12614c03f2b2603925f7c76b02de36325f6c2e70a320baa5efc01d03264eca5eac2e726920baa15bc2e7056e01c25d9cbb31326240c1ee4bb39d0a264a5d3c2f1110d078627b81e096fb204436d86e519ea494449e46a3895a4d74351875100b92d2e29c860c8fd319ec3f44a358ec2017478b49f3a4a24de24d9c4af19ed25d631d81dc8b2703d42c947e98cfe1d9a38bc013042602246514565821a26ca231c091051502ee05d89f308c62cc40ca8bb30fd235543158adf0082128c24f8b4b12ea2fa451a8bed03ae209c6eb8cd1031205640ee8c770e8e159438b8d79055128d63f48463166202ec9298a3492eb1fa42318b310176494c6ac47e988c62cc4ac78c7517dd118e3f4846300a625d245ec5650e2d118e5f480bb0fd227cc2318bd517660714434887317de2fac95784eb1b4a4dec69e89c7174e11c45be87b90eba064445e8bde8fd325d45d98c29189202ec3128b6b0fd2351a624cbeb10da2fb2614cbed10de2fa25c9cd4d15bd2b3e2da8e88810f021ca4147a98026578a36ac2110102536205dcacf01762fb43d4958f17de21a436a8be8817702ec4378be91a5e1ea205dcd3b17da2fac63a887317de2fa4ac780bb1a052d960d28ef88dab02ec624455598962b7a21ec81f0879034606885548b3b1b542ce48f7aad24de2381c1990c4a4c843f88ee729da204c48787031b3d118e5d988f717d2118c43c8bc288c730a46488ba71ad223dc5f489f310e621bc5f58bed2b56118c69f937b16fa2d945c98a2d151e33a2614cacf0f5230a4ac78d68992335ac5e18c9112a235a26b5cd6911ee2fa4957886f17d935a647b8be91ab321a45f74b4b8c522df45d389f31aaa18acaee8ca1172648945a58a9d2af523de47b8bc31ab221dc4388beb13922fb26acc8f7178635164358bee91ef23dc5f68d451ab2274469d4d5991ee2fb469d8d4511ee351e5f68a35174e27ccad58d3d1b4e554c4c98b7d08b225cc5a5957b1725351647b8bed0f5234bc69dc86d17d534be4f98a35094e1a8a51ac86117dd23de697958f17de28d456788f718e934be0298d0394d207ac5984cff8cbe3534aee4cf7a86204440f14cd7832a16ec18a80df19ad33c600a82b099af4aa466b4045839601140134cef8b760c54a5b87909487024c5214ce985220cec1b2911c990718946b48c8291ef355431580410c4a2dac32f865711ee375ca58818903964aec0eb87c319e130264e89596942f4be476949d1a5d61bcc3128b6b1811118e32b84631cf51f46977846529f61f043e888230cba23dc32b89d10b3a3c3c3049287142e1584aa78651039a0aa266bc79124fe52dc161c2c305d1329e3e394fa992307b45984c85834a4de2641c4a10c4a4f3c5784c81811a0a1263fc6570f8e4aea615c5bb185531e62d4805c98e326644084c2ba50a1e442f485611921234606b92de8ebf1fb4ad088570ebe1d6441488d0985307cc5e14a3580a631224bac1eb14d1234678a89108d474c6c57845d181224dc22b1c44917151466024958288a7114c28c444988922e622a2c6a3158d1306661841a8317043416285b503160ece0a5803f02910c8e162944b0295040e5a788770205033e22d80cf12e90a6e82790b9072a469a138d03122ee0e648ad425b90ee21ac67442598ea204342da85a512ea1934aad418b821a009ca2a8df50211040e634886518d9018e616947a80a713b4231807108c6018c6158271272e31ac05d927d130234bca42804f001616ec4f0878d11ee195c02984eb13220e34720843b0afe32042b081d702060a6c51a406384e2118c02980bb24fa13ac1d980710016158c19188d1093a48940c58c1d09820c7c2da8789136a174467e8087036606d4a5893ff00c618642a282af1c72202c49c8aa11b22304c12c820304b52a865508493059a2912550c389071a525a2a2c1b5054e33440eb8544936b02d4545418ba44a)) (q (ReplayFast.packedGroup 6 0x45ac46288cb105e0f341e8866f116646148ae8793077e40cc1c183a1035a053c0b5412980aa383c34d8895112204a2461d1fd059a433a448ce0f0d36284a3a0ca131fba211446c841f912e03a4545812511ae40ca115c6b105de0c7420f88d521a504a611587411ff204a48fe812f0e0a21123a0c071059a433c7e0813305fa04bc382d25d11d613841af45a780e21edc44891fd02660bf42d388db0e0a249c1568741063a212c8694891859a433c41ac7070b4d1a6e15988350f020acc34d8835a3fa4334099802f0f66285234dc2b300ea431c86786930e0e1ac409982fd11a6236c92e8971124e23ac1e4c72303ef1cf4431835880eb0acc49d405580aa01c403c8e0f0f6e13440b8909700ea3f720b8c89502e2431c8678fc1216e00c4448417183ee01c203cc3c920e5015615980551c1e1edc03c9097219a433c3ba8e5280f3383c05a802f142a232c46688cf1166225c444859722f63f748c0918322d61a6c02b87730e0e20d439280e5008e40cc1d081ad00f213ec0b84597912a00bc51e869b1c96165c7f644e7835a34aa02ac0550f6e02d409e88c3212e433486790730eea0c640328921216e046426e84e702722aa2461c2b300aa00bc46190eb2222444c3ba869515f304e4270933291870acc09e87b7016a0c6403289210232557427388c32302460c3b98ce7105a12fa461c12d112b1e043bd91fc90674be4419412d94d62dfc1a08bc480ab01540968e0f218e00c486790970ede284c7e090b71123015c0978af8825b0154038812d079107de5b88a68825b01c43b787b7142629a45b88075a30245ac0968057005e06bc26f80751122225446388c32a3207dc1c481d322ba140c8bc4b7180ae00bc038812f059a472c8fe8af989ba0c0c6ec835e94d33f741668ff8942704f407443c9a1d60b3488840558ede0acc1e48e5f05f201545a344c99fe63f747fd8ff90d36307a17cd0eb20e644448898fcf02a224ac212405585661dbc70787b700aa0c5c7298a69147a1a6c10588cf1112392c17c869d09ca45ac8c1917910961324509810718d929a67f98fdd1ff63fc4105892b0d31015602a9097219e54347e0405585661dbc7078a3d0d36082c467888900aa1a740358e4b05f346048c191850e0e20bc391406b9ff239144178ffc80ab1af412680551c1e28f441a820b118e23b4034806b12e61edc17c8d02906b082c4668897005e2dc217cc2f90a5213ec37f87f1025a2be45348e311c5e20d2681c6bd049a01a44b98d991b2e3f747fd8ff91c8a1a644178ff11ffa140c1f58d030a72203437f4e5f85661edcacf8e5e87930acc3b783c91cbf43ac83991111277054446388ed027213841b043c985661dbc70783c91276394a5b8c12516e201d2729d097218e433c85b8fc1025e00c421280571bb323bc4498dd892770acc3b7893b14792dc65b881af1fd9392e0978af89c8b3fec6738ff8947b00bc8f891c522f63fcc34a84dd147924ee159820b119a225c34d802f0ede24ec02b812d00ea2dc657c81af22d52be610588c711da1a6c0178425266613748e6493b805e0acc49d4a3d825e4cca49dcfed1fba165e26e8139266513162e080a5147a4d1a1e4c6e90de60acc3b787b7016a131418c813d00ca2484a2481192aba165ca57867f0e26139c052882d0e86106c4198cbf008e1f6c1e484750a0647ac8f68ce721891fd602f8b708a97152449d453d80c20a0435e88e1151a027404c853d0a96066430c897f0fea2be2140c06105020c2a50cca192a5e1402229cc2d08a537e65ec8417177d376e29f928292771e1449d4c399bb6153a5cec0310d1a01dca158c62861700fc0a0830a96f725bc47345a78266542c2d34425825e1092280c771187100de01b94e10a012dce01b82d30ada23fc93680d296e304fc04e493b8d6e0a0c982485b8d1215b475745998b324e7a398cabf05222af2397cb751c8a2ec2247cbbf177a2f0449d8e10890712bc3a9885a85ff0bfc0aa447f890637e45dd847f1739120e5d88bcb09162e7a23dcb7514ca11e607a8bc088e711e423d8b7308e62dc223ccbb116ea121c5cf4475891e11e423a8483177511e65b98479170911ee23a847b17391cb6398872d0e5e2dea722c29116b91cc65fa8b850e622f9a6f7cbdd09f62f4a613c0ed0561123e5ba8bb1091e2f2a5d0c2f51bdd1ed61738d6d099719b43da42b589962e8415a8c269c7b00fc73f4c89867640fa622c2cb19112c5e159800b08dd2c466228221009a06da587ca0919d1164645385908e371c6c58b871f161d1c6e38d871d162138e61c48f769c5b0e848e54e2982b651ea712c0d7132e064c0cb88d09c43037ca204e1d8abe571270dc7c5030938669ab8105013d314e22c945a9727127c32f8b92927f0854629470b80ba0434162893e846f1c2c02c86b1061208dca85873c8df71e1442a46b38d661bea511c50b144626e2677c5390df1143606f94b48117022c2864c11a8ee052a161ccef01be0b0a4eac77113a91cfe2448c108b4f1ac439f4453857a169a224c45308912cee2568b3a98e70eec63945b981be16e2525c2d314952636251898c9beb0e2c6fa44bf897e533270bc0532a39351e27a8d469c270edc91249b585c226d2471c02f11c523fe2b688fe911f1fac44747a782761e9a1dec3bd1d31384605d8bc29c1f012cafd4e0d8e96) (q (ReplayFast.packedGroup 6 0x1e34007c4e10705000644a80550252003c2b58579000247f486788c31e0e47cc34a8071041619ac4678529111225bc49a803d1ff600a48fd86d1100e473201ec129028222543db8075025215d43db87890b5a012a000c12900aa1edc00082b3007a1c64764403d856604a43db82cd0e323c12000c129001e15ec2bc856b112a01543db80b500e2037c0008dd11b9e433476490c70e0e1a4c3928987111249744798699218a00f47e08303108a0d6483984bd05020c5c3c4812c807b0c7403592a68003003c094807101be15e42b5889500aa1edc01e806d00ea039c0008ff903ee4442073c28101ce3fe48fc91cb06061a3c10640e78d2a015c4c5926304163fcc8f791c506060832000c057130e262c92e9263041610ac885800100ef0bf4670407589da2f1409684cd09ba0c748e1406d8ad604a42bc803d00e215d444a87b70f1216b42db8281009608ac0b581f90d621a5402b8075130e082c92e88451fe5012e02e80df01c202d403b8c0100be387c08d8027023a1b7437986e9039637ac2769359014900f67828eff15ca015a007c0550f6e04a405a800f1e0e00e601f814101c900a6707828123e6444c10582fb118e23b4098835a801f225402a81290052049409e81411d623b24782830309c20b34383869518864ccc417803d00723c2477f800f1d7500a644a80550f6e04a405a80e7056603940148047007e012c7648f051d7628543838695118a232c46788c712da22cc44488ed0e461a6477e806d1da2140c7758395194a34aa073c07101ce00fc76482cd1e0908ae17e83031f9d0836355880709ba0d5444e835883f33fe40fbd1f1108a1ecc105416ba2163f3c1058303118e23b460140779836353a03ac707118a233c463896d111223b41e4406d8d620bf40fb405580da45f403691f7112a01b43c6869b00aa01b43c6889500ea01c416683be80eb15ac15990c923ea1c1c03a406d80aa15ac094857900da425c8c0918322f61a5403b917f0a5a286203bc06d025201548c1856b212e4604383877300ea01dc7ee857922f613c434a802f03f205ac87586b1108a0834469838512e224b44b487210a0a1e4c3d2882d0bae3c4c8c2416b80aa15ac03690972302460c383877300ea0acc09487b7052e05ac2dd84e909862f120b5c7b702520154036856b212e46048c187070ee601d415982970d2a02d49aa903302d6233c4448721105a0e6c1154297862e3012115d0d310b2212c5fa8b530de61394052416baa320e848b54077856646043b987070f6e04a426890eb0456301203ac69529b60542036c89500aa04a42bc856b00da01c4461807502d643348638fc10e0e1a4c097830300ee41cc358813311a6236c92e8971124e23ac390873d10c60d7a03bcfc106061edc03b85bb0e8105ae03882cd14d204bc181816b22221c14099416b86061edc0b585bb16fe0c5c270817189ca2f120b5c303025e01de03887b714ba0c5c86984e5099a299203ac071118622543db8129016a04f403a90cd09a21c1c839822b0b4e162c360407580e2230c44a87b7025202d416684d12222169c2c586c100e204a405a8aff045501b602a856b025215e42bd80df00da0acc44a817080db0acc44a87b7025202d403a8dd11b9e433486387070d261c944c3888924ba23cc09984250d3241cc7e0806d218901d615988950f6e04a405a802f142a231446788c724ba22244768133084a1a6426480571ce639d488891eb00db0a5c18c806b83b21ed202bc695183d015602a806b00e2015c0b5917c80af1edc09480b500ea425c8c0918322fe00bc34a80e9027a3f7402b806d083e260a036c6ab0a022a54294852d00da461203ac0710f6e04a405a8895118601d48658a131f8201dc99e90c680eb01c409487b7059a47e434786ab00ea3fe4097830300ee47c4270835f11de22046318c410a52347c8ff40778a5a2e7203ac68f059a00bc09e80e7008e012c82d91f10a5a318c4be88c71c5a53aa035c055056601dc03590c9112a01d48fa429786324dd2035c055056601ac03bc129212e46048c1917f13da1a546738151105e233c8c2896f0a0214a4296806d9a3e45ea035c2b300aa04a444a806d00d647f48fd90cf0d1201da035c89500d643347fc91f9084a24ac471406b912a1c1c03590cb1f821a243558303084a23bc47588ed110225b44b886d10e7a217c14b406b912a1a540a888cf118e25bc47684251fee01ac28085290a5a347c7f94171a3fa24ec8674077805e2be2036c129027a225402a8789027229aa02ac12900aa45f4094805500da01dc038816ba3ea0b348644077856645f48fb813311a6231c864815123e901b6094805522fa04a402a878d0f6e225403b807100f205ac03681290f6e05c4025814b01cd05ae038831916fe0cdc1c14077912a04a402a82b302d60be444891fd00ee433a448c2b3112a04a402a878d0f6e1d0403b91f48e833f0485b830309ba00165bf80051789165e0978ff480ef04a4017859702a24d944668529112e01dc7fa416b825201548fb82b3112a04a402a878d169a01b43db80b5050a0c64490955d17ea1a6c0b583bf877e472a34dd0b7077f13741c1c4ed178905ae4308ce682533d2c1b140558f6e02d402a80590252425c8c1802f0e82460c35891810ee61c1c707917b09e2425c34a802f03f60acc50a8ce7143e) (ReplayFast.packedGroup 6 0x27dc26e8877068a2fc403880d325064b2c36f956513e601d2079c4ed01e50af65ed886117b904ce56a886115ad03ce000806d0f1a16f494185b51a5208ac09286c9000603ccad2807508361f143d180d309ba083203ac07510e221ac5fd40f380021a8437f93110d7a03cc6558a4109ba04ca079c6bd034603cc07040d39f1e0b3c77891cd239628948e2802b01a61a4c452888907250a5e82d8f370ada4162115c4ed04561bdc37a889504df2f1443b8bf0845713b4115426b91722fe44308bf68457000c0368125000209fc941813309ba225411586f3178908ae001806d024a000413f92830266137444a822b178904ce0998ef0845713743c686dd00da16d469480010d421b240fc841b25f2210c3d18655041b2efc5de8bc10a5e3842099cf8f059e473451290fd005604cca0080d283f313840d1cbc710da2f220b8c0290b3a29020b5ca6d10ca29c203ccbf510c22fca036c4ed02d60004001811d00f205c402e81f90de214a4350820d112a01b40d181351f1e137413a8c6683f30004941816b000604740d1928304d505c603c816b0002000c08e858b03f21bc4350817109e6083635392cb197a1ae425f41f98b160474941817182e2068e0d18ea91e0a3bc477f84dd0ada2a9a0d1c22b09ba00a451281f9062e2a0c19e8a9682e3225401c959f02e2068a03cc16b112a083403c920d187d08360b5800100060474106878c84af29b443b8a6480db3aa47828f0700da3bfc47f87070ada1a4c457420d841a14a429f825704d700e4acf81390345095e12b84dd14c9095e7c791cb16e64712115ca7f154e09d4512420d8d424a0c37f86bd034604e40fc827509ba29fa0fcd0fd144a097c54141a39d523c147688ef11dfe097426e856d18c905ae001800104fe05ac37986f7250613b40d141f79d52074e782856d1dfd068e44a81a303a605c409a858b0b863e6a0e9cab11552137451241a39d523c147788eff09ba15b4690416b912a003c276816a82e304d47d08f9f106a3d6a01cc0391d5204ac758416b8006000437a928302e2137436e878d0d421b2408e8bbf177a27ac5328bc7100605ac97c88430caa384427d95bb026a3e620b5c6f50dba1a840b541719f1e3bc4512813514cd05ae26280a50e2621543018617037e04be270812d958e07c4532411d85d6068c038406dabb23aa201cc12f026a3c92014c4cd1ad1000e037806d112a000c0a08028800701b400088e51a5a000c16f86a10506012444a9469185200e42a4878d16fe0cbc736853c81cf02740508625134d01e650780e7069e3492036c06d00dd01de4328bf480df1e24025406d80da00046dc804b000201243c6813d007201bcac18bff00ee03cc1978b3c80ef1e3469485bd00021a8435e86ff1b565594ad284e100eb2f244308bca80df00e413f832f09da13845ba406d8002012444a940d00da03a407282b301620cbc01c8b7f14ba1e240798b3d0dea2ddc03a807906b204bc03788ef1ff63f3c96b8076823709e412f910e81e703cc768825d1de103ce12f827521f9039e55a886d1565038643b887118f501e676d8f071da20bc41ac88ef11d64b5c93d93aa80eb225426e8ef1239a472c87e9137046e1c1c17e86b111ce218c44487230d26471486a91c680db0004024889500ea03a4072801b0042008c05880790f1201b4535407984a61af439a824d0cca1274270806d14c901d60008049281a2254072801b016200e403a8b4d167a1e241988735093a107402b4075912a000413f8789001d01b609c8b7880d73b6c78280af1d61015e7788fed2396206c89b403985ae0bdc17a8ffa800b451c78191f910363fda000c001000a425c02b803921d6095c8b5405780d60014094814122f900e60358061007204a401f80051c5e38c400082530f6e02d404c809d0c4654b402e802703261b1c5468319062e015a01cc00522fa01ac3db8129016a00e2035c0051dc6001484b800104de45aa02bcfdd22f2078c27484cf00d500160008129000a0acc036805700f2095403a8141219101d6094803f15121eda02bc001000a01b41a288c30566225412981290f6e03840a0805700ea4322070c03f151101d613682cd23f1015e09481410f1a238435e8a8d062e434c2748e9d1096349a002c895000204a43db807100ea037c03680e1000a015c3db812900022254038807501be01b400280e10f1a54d45358be1067e0d3c5bf8bc50666312c59980f31fe9015e094856b112a15e402b90cd219e3f04863822b0d26039c60f4057912a095488991111f9e08ac02b80e7911204c427088f306b90016073878914d60cfc1a7800481cf094c14086bd0f1a2a345358317069e05c2070c06d00e204a403a80e101be000412987b7016a017c70f952d00ba0474aa1811a80eb1edc09480b500da01d401c90c880eb00043db8129016a095403a8039221901d60948001112a51a4134826d23920184094803f0002094c3db80b50502238435e82bd0f1a2a340138317245e3a745fa8bb5166612448f4406d800201b47648275216d01b6000826b04d23bc2035c1d316510156654826b04aa3b42000c05500023b8c035917d056604a438c87b680d700048be812900aa0004771803f2302460c3b98707212e1edc05a814101ca1a542b585790e4a2b948bd404b912a003a01ec4e11789000644a80010053)))) (q (q (ReplayFast.packedGroup 6 0x4d4535468f800201bc44c806b11921adc20d8743138a1d94645870f0e1a1edc08e8cbf1086012432b868f29421f1c747468f81d209fc108812f0fb519ae3db864797aa22d2300c711098114064ed89c3067e277a12dcb4f10ca2d4a037c4ed00021e1403588c90d6e1414379825b124a095c28087b7023a0a0c024806f016220ca280c8c90d6e05bc0378283025202d401f883284b71404520834104b5003e20f800e8a5f1d643b087b7025216b405a86eb055e037c2df406b8c0214bc1ec806b0f02472c26e866480d701ac007452f89da191c29783430ccb21bc5e4464780d600f2300c4ed00d6533426e85fda3961e0400745ad8ec2017418f93cc89d32fcc4388bc4899f1a8462386b70e22491c158801500464ec4ac142f996fe21bc5c1412f899214f45bf406b8a2a00043b7812f024a0be42d682ef0ea6180425e859706da162408e8049099e0acc1ae88eb24f617f43c88141027a13a40358325023517f6000836d0b1217f2300c0010b5a1d4c03a45fd823a14646d58bfe8b5b13b417c812f0a2a000403a852f0b5a18042e1d4270f2216ec94189030e961d443a2865d10224dfc1e48f150f9217f408e81a50b851806481874b0ea21fb43a2865d0dca1bc467a859d24a2174c30085b724fe170a300c9030e961b949288cf50e8a04741e4851917fe548449e837908b612c472881050481170e16f94530183196406045b78f7632c22d6c07500021d146cf426d84da169e2708b4485f300042d3875305f1169e276812f0a2a326c03a80010e9616d402e87450de632442dd8d9f1b8e0694941865d0a5e094c3b793830f921a94aaf86590182047409e814109c20c746b180050a5a2ef2060c0c1184d001e3c285191a5a001a097c4ed025d165e5568b50825f04bc2d3800080ab1edc094831b016a509402a45058a0a165ca0e45a780ea1d4c29785050b2f0d0419e8a58825f13b4097458b81ca34bc29ec04905be03940588240825f145409780748a5f2dd44388b82825f554c097413590e629b2003c135000d015e09e8790805313741298029239644dc19283290e1243f47f6805711ba0a0c35691c88a2b13b40d1450596ea2d1419f8a648347068c199c877066514065368a7110ce2992273c4ed187d09b6136825504c2432a136d07304da443a268c6b70d7e205a267cbff044208943e5881089931e0420f93df23e9131615982aa898721e469244918f6e1c446cf445d8f0247d2215c4ed097d10963508c96883f1e043c191f8883b228440844178c422daa1e4cf1526910efe32f95ea85bf0b7c9ed4393a66e07921c1c32900dd0db62c487b686ab3e741308f5a869f1b0c065424184823f5c1788fce84830bd4120431d9d620bd476d4135826a3e6a037c5971e01012e14386c32b2900ee38886c31b7d000e71e828c8003000401d80032302460c3b9804b0705000601d80032302000418e806f0076000c8c091830ee62f5c18e8001105a106c3e387c50d4e2fa48bd856d09f63dec5e6934918a21bdc12982b313aa45fa037d1830ee60db45e289f717e620bc430806f09ca46145fa8b7f094e1a949bc9529105620a41aa8ba902ee0d3c116851521d50db6435887117ea4dec5f9435f84f6099477190eb008631521a7d17f26f2192c3f6916b1636205c1a7827b0c0252f47714355905220ac42487ff0e0e094c66f917f0d121aac368897b12da1cec2c5834f96360d162df917c866f28ec4388a48863b00ec001918123061dcc276826e863345ec2b68f7a85fb349443b88711a690af616f836c846f26741f940e18ada45ec6ed917c807700043c687890d4200ec36d80e10b5a0174ad282fc81c30004001803b23021e343c486f31bb645ec0708f7b0ada27bcad282bd08361f1c8d98b8f2b060e1c00b925a81c3000401d87890de6012428c8bff2aca0384ad282f881c3008c69480e4807713b4001916b0f1a00ec0008789046e0384977831c846f16b402e86a10dba285c18c403b89da08dc001916b068a1e243c69181000200ec0708f7b066e15b429f917a868b37e45a343378d424a0c988917b195615b45208bdd10ce2f62070c1a301c2105c199c87117ed00ee001916b046e1e243c6918123061dcc00080490a3236e45ff8e0f070a4484159917b0d260ccc416841b246246cc4808987131640cc8ae927b116200ec48e84e71fba51a4771433380060c6211bc4ed000600043c486f504fe43ac1418ee304a6460c8c0928322f61dcc11b8f7b0ada0cc65ec8877177d08de8b58db9224208dc424831d89be290218cd16b09be068a0fcd27f0b0d012e438886b17e64bbc5fa40038096000c3c68789000216b402e81f92b4a1a8436d82fd942e0be6276807485d7570c53742d7809201442c341f989da07e2115cb8310da2e020fcc0030f1a16ec12b81f904564bbc520834f059f21dc5a7422b83460d3c07041f980061e342d6805d00021e2435086dd142e07e20fbc6090c8e2152079c1911c0901be430886d17ea11745f84003800601ba036c4ab1d39000e02584ed0002000c141878d008615243fa8c791a5a2394036800105061e342a486a1262207e465580d389c22902036d5a52aca01d2001c001000622540368125045603cc1678bd701a649a46d592ca81a722545a680d304ea07da167c0f3045601b409280010d42000c44a8bc5169a) (q (ReplayFast.packedGroup 6 0x460471886e50f0a1bc467a92510922034c08e85b724fe160c06040d38e961d4402e86e524a233d43798745079214648c2893d132620bc56a8b51175a10148b5400f800e00148c08001025e01d420d87c702d645fc3c8849103f209b40b893491d1e4b2c0078f7b008645ec0698fdc83f300040028007025e01d4248918102d645fc344841b0f8a1f1c3e1882d0ede1ffc12981d31ef60474388860124b21aa412d938b0da24e5c648897d0d4e24b48bd825710f621ac6f741d384a61a2416f92d522420acc918898b11021b5c36885290d5a4e44875917b04fa14b4771416b88361f1c35b86f30c0205c202dc32900b503c68bf87ed0ffe094c6a0916b1022139440b84a7094218745d4927f196a45ec8ae83d121d609f40f38ee31fba14b41688cdd01e230da08dc7570eba352419b40d39dc6029c093885a80d71ab4368405b9fba43acb0d805b29f1001e00291810002001c08d851508361a9406981f902d601ac3be917f0d6e109409a827f27ce210c8b590eb03a619541e88ee522b907e606985150836046c0028007230239ec95786551dca45740e981f922fe1df45f8880722d507e6906827f22d60f4487541d3975221cc5d5406b928605ac3be917f22fa1adc21295cd191601aa069c11b0a2a106c3528005000e46041378c3f0efa208c8bf8843241a195c32a827f06623b948b590eb0e3a457403883d1042254ec617928710ae034c2558b9f10ea2eaa069c515000e30fc41188430caa106c0029181000209bc3be917f241a046c32b83310e3a01c4108953b22fa1a9435b86f90a7e45ec2b68f7b1b7209fc06980390075046e00087b70236074c20d80010f6e1c4400280071c5e4604718826f187e1df4411917f22fa1adc90688c9245635242a487f319de36f414241d380021edc0d1811b8b1201ee248800080d709fcb0d400789da001a01dc04908361a9435b827f106602c4b0d4007800a4604000805503461d143a987510e96106c977805d2626500c198800709224d243538318800f01540d192ef06621d143a5875100ba500c989882d0ea61dbc8c0825300761a943538ee51c1a45ec8ae879309e21a4c0ff800722fe15b47bd82df25aa448415987092462261c4c5866f11021ab4875827d1dc645ac29688070dad00ee3b791810f6e04a484b93db053e1a54159917b0416233c444896f0e46199c8be878522fe1b4c294852d0b820504771403985be04f4b0d400f8bc60c8487582671dc5001e3c2917c800b0014003800e800b001c035841b00021e4401c87c30f8e1f143dc8e09073a00140b8807b00a64e5ca1385b504823b3401d81f926923a3c021826d067a046c1aa81d3177d09b65a2886b16a507e6003806b00a609b20b8c66b083501ee035841b00721f1400287c300021ee41ce8501000e1e44300874d03f10016276825300d6106c01c87c300021ee41ce8e090f8a1f1c3ff80070f2204bc120817119224e5c2da8ecd000a1c4401d9259271601ec16f84e104af06145df8b8b0a8a0a5a03dc12902820a22002c125083e04740a0813d000a0c746b1852d00f607cc5de417188361f0c3dc839d0f22095c361874d04b605c408e425b8e9a106c3e187b9073a1f143c881f9882e170432b84910cda0af40fc425788361f0c3dc839d0982180450b87470f6e04742e08049277e162a120cb8510d62dd2097ca0510d627aa01cc06b0836000401c87450ea61d443a5805d280604bc24888b503733a3c6788bd4825f01ac00080390e961d1420d875100ba500c41188430caa1d4c97780070f461cac27681b9192204ba0dcc0d31cfa095c1a08bbf17162f1c708847b1782508c4a486d91502058c2a28847012e188c0dc4171848234dc145403989da0152003c00100d6232401c841b02e21ee451a80070d1d05c6003803900d6232400086b7083605c46d287610eb228d413787630f821e6c3c084ab236221cca444171800e139a0b5cbf510ca2fc209ac70d104a361c97c4007807201ac464841b00021d4c1ce87b9000e014c02aca41005321dc4358bf8800f01ac01c88c900020e7420d87b90ea605ac014825b0eaa01743a488c90d6e106c50b9403000e0152014c0010f0a00e401485890f6e0a0c1c184e4805300e400087530ede01ac4648a41069604d401487b6826b1d5402e831f02e100e6000806b007204d422e85fd8a7a1a6c3db445d80d6106c09a87b90072232400086f70d3239ec32b85fd09ba13b44f58bc50eba16fc22e469b88361ee446486b70e22361c300469980721a3e2fe84dd09da191e5e2850b90d22f2a09ac03909da04d21a1c711248e39dc158413584de034c1a1806f90e62f1a01cc03900021adc035806f026a14f43db850b1206180229ec41b0f8e1adc28c9583023a0064300450b80d6014c00087b70c0227ac267c70b1cad04d63c280530d6e106c06981350e8a240c264833d178e500c5c58413238d13265a78877168904d612d833d148101be01c806b00a6106c3d180010e56324403792ef10461d444218655025f13845de8bbf1c22142c5e040d3970221dc5ba406f8de600e4035805301a500e600086b700d6106c037868f092200e4a5087c7099e191a01cc06b00de1a3c73d86570002124435b827f050600e409784c9023a27dc3004039892204d401c811d0a7a2dfc4398b80807305bc16f8038826b) (ReplayFast.packedGroup 6 0x10061bb8ad487ff1fb49e884a500ba1d7a1f6c16f05d10b0e2dd82c287d321dc3ff886d00222f221ecc2b308d90f465e381ed16690f265478d8f0c2e003a1c1c71f106d004622f801100e10d3e4748b1e80230d3c5fb834f05fa117c5dc838329a22eb41e48a6f1b4a2e0c1b98291000a2d44203833500210f264ff958b03d62cda1c1c34f1829004688f801121d10dce22f937d01220f0495a8ca30296050c00d85bb15150d3e17e845f10da27f45db886f17e2562c59a81c506aa021ca6884eb1b4a2eac2388b810d9a246c45f91df01de03ec1a78be286ab07ac53640858c46483c04980852a3e23421a7c5b50ea24f642298148869b0a4461042fd88be01c41b983c915aa0bf459b834d094e2ee422f936312a22e0c118834f17590d362538bb913fe117c210946d06aa2e0c1188291069a2eb49af8b3b076e02240d4435593fe51b45f9845f07060d5438e80dd17b50f261b9886d2b1e2cd21d3c86f17e10e0e22f898d06aa02240238e9286e707a4569886d15a90db622f807086bf34745d44355894a3164624434f85220d36204848722710d2e0c88570860b069c2eb8304868b13ec28e8a22867b0d341a58a6a866f27641ff8403169d0346309860301a10cc61f69528863b0c7456083f715850ca60b192670a890c76200840d170d0c6640e882117710c160c287d908810bfe2ac8e0a85fb11845fb42f983322d2c1f942f3838a2ec2161c46d062a49fc16140ab903202aa16fc821087d04e657d8b06826304c47538cc8826304e409881371d490afe584848b160502ae05582f31a2102ae05582be85a350c468c42bf86e6308a15ec4af021605c406d8556852f1f8c98a427d876e0fc20b8c10b028500c654686c500c226540b8803084f71bcc27680a480f701ec27442638ba620a41318856814f181405340078ec20174003426780860532131c65d10a2053a12dc15d06f5095e4358bf48483330c15f421190d229520ffc05301d107ee6f0879683f313d427b8d9483cb005c1bd409d8de61bc404e41d3962a21cc4328b18835b0c5c17f419d9b4624ca0b8d2eb114e09420b5c01319b105463c883210f11053e32880bf0ed504d642a954f250d00be017884d02a1049e0218e8e8237237c43683a6820f1f0470640e79016203449780e681e30acc07140e18c762d82069d56103b9033630e862124fd030631c8728814f07743cb40a1836e1e5a03dc8790cc9016e769864b0b0900ee0ca81e4807327043cb403789860bf2018c8170c420282015c6a1188d0046124824b00364a4a007d56910a9001e18f8106800b2d440608b82800300148c08007001e00ec3f6801122fe1df4000841b0f8e1f145f494ed033900060029181002245fc3be803b001e001c00084e907b2124407880d31699004601d800f000e001400086b70022106c3e187c70f721a6c73d81710cae1bdc1a287571b0e1d72008c0010d6e001c01d87ed001e001400883d90ec21d6402e917d005600c435085ad1bd604743cb83c92aed00c63b087b70a5e16b437585c680571d8402e83d90fda1bdc37685bf0b8e16b46f5852f023a1e5c06f95771b664df2008c0010d6e00ec007800505f2004403d86a1005627dc2748b4d277625cc97d8ba88057001c00086b7001e1a8437e862100761fb40028e2f230238c48be854b0a7e14e4771917b006200ac08e80490a320e148b592d9236640cc0d689010f7a45746958d49115a1c346fa8dbd21d500ae35b86a10dfa14fc8bd86930a521c4492382df18ee16642d58f7b05663f7407080a7006d0046276800500f60a0c771827f21d6001c37686f704a6003c17c803b230200048be8011023a586c01c93e0802345f402c81fb22d61adc3f68711248e0b7c08d8f7b0d0616dc01593cd24fe45ec278856d00b63c543cd915d0b323f740538127019a227c44d8893002237d4214814f2066069c455405b8fda4b0cabb8965276a1e5a01dc00f000e1ffc0029181000200ec09a917f0efa1a244fb807917ea106c3e387c510d63844323819d29da1afc0fc84e50c020c9402d4135801e001c00081350bfa04d4000803b001e001425f859722fa0db42a58ee322d61394131816a826b000435b803b001e001c00286f70dda074c20d87b9026a210c32b83450eb6361c34241d3801e10aa01dc00f000e1ffc0029181000228dc01d917f0efa01e45fa886108361f1c3e2886b1c220674a7686bf19161edc08e81d302e106765ca8ad1030a05a4819403b801e00043b48a37000e00147178e310d6e322c3db803b0dfa14f428f84bf03fe139422d83e912fd00ee00780010d6e322c3db811d00921d943878681000a44843b48a37000e38bc71886f704fe43ac0ff874308361f149ac880d10164e448bd8ae90076586c182859f1d2204348bc861909da067425c41ff945e586cae6917c83f345ac272826502d70c9487540d3a2d6099413d90eb069e3b8a007c4ed001d03061168bac801f001c000800f0e9e1d543a9874900ba130403a400f801e030403d80d3000a45fc00380010e961d143a8805d09821fb48b5881129da170c3e48f15236632d41af8387167d04be0f98ad481a701ec002800f000e00043a587450ea2017426095531b8e1e5c351955322d64e0c3e48cb5030a0e1c5c38ac108022e2a060c00700021d2c3a2875100ba13043f680051c5e))) (q (ReplayFast.packedGroup 6 0x63c703913d0b7a2ef428e8961111a252c48589b926620c4414b41a9801e11840b280c9178e21cc2154165810e003c230812d01922f2c4f5937b0e56059470b8ca7143a32f42474165801e11840438797025e03245e587ed08ca0f24411872f16ea1f1c5ae842b067605944418cb9177a384400787c710221b24230911f035606bc75585e9118105965cf8b7516ba584427f8b448193003c2308ac6810f04bc007846108ca1e5c42484b30462021c0b284750e5e2f1c5cf84092271021e007846508c21e5c0978849096608c4096870b010e11d45ba872f173e4bf400980c9272609240d48b44810f003c2328461109212cc118870b16ba0afc57b8b09010e2c0c14892fd2726004c1248adb035308b4872412f801e1184096879708ca06846c78edf025e0cbc5e589eb0e5e36d42568c750ff2072c13e8b13289606a2197c00f08c22544586412f825e003c230884900a905964328b0a825f003c2308797025e36bc5e5412f801e11843cb81a10fe21f1c2328d8f17622db40968b5d10921c2c0979393072231c431d81dd253a0fcc1db83b5056a26440d58af7069a2b6a097c087019321a4215408790d22b42042c0851375003e04380c9001e2fea043c86b01922f2419780c906620d3c097800f04d6117c0438164869f0cbc0648bc9025e05940078c0904d50cbe19780c915b22f22197c32f019221945fb432f81922ee41a7812f0c4a0324007836b00e2117c51f832e86d704bc0ca8f0b07820f1431281bf2b7e03240b2800f056611b46c7938307062a74378836b17fa007c2aa834d16a10dae0ca83fe869f04bc0808164825f0d3c064812e869f03245e4836b069e03245e480c915aa003c5dc8b8304d60594064842110422eb41b9845f00e20a441b643738b7a16ec2da8bd117b651445f2436d82ca0324210845f00e23074893913d066a06ac2298b5086d7032456c8400869f0d3c038845f01922f221a7c0c9087e1002197c4b306170654ac341019dce4c841e283b70615021e312808709d656fc4a7838306d622a43728101159e043c3aa925f065d040602e8027020235643a4895c82ef16d4a77810f0a8e0ecc292809e8237143471085bb1c310326430800f1776032400780a510c2003c0bb834f023505de0bb862510c2003c08d8a0513360f5a185c625032a33fc3f889ad26320fcc3798c1882ef218400783c3023721841f480c986da0acc2368861001e046c22e8861001e03244368bf8819303240ca82b315b2363c08d862b1aaa28c41e089808237032423e811b08f60594275800f0976021c159836b0706024445488e502ee2bbc372809100fe56fc31285b5027e1e14185805d065e37341538d588237003c064886108fa05942758c4b032a0acc3148d8f06e612ac1488edf010e21b408d8d17066a13fc89395110b4112ae31484918e16577223ec1650192274423dc00f04d5117659c81eb14e10e0ea768811078a389a1b5c62526e623e40db41c9964207ac52e41c78eda1e2a064c0c910c2003c5b740c9856611b456c80c881f32b5c0f88a70819310fc43082b3103e0594007844308ba07c45018a01170a2ebc1358a71052211ec2de85bb0b6a2f4c5ee8be701920e0c3d192c3270620445a989731b1e13fa064c5590e3e121c14889b1136e24544a389450d9a10e452689b90ae615bc0e481c706d603e439b8733019213f4442447b801e2e141598165183a449c89e833503562d4c229c45320511176430800f15ad114e1e29382887f0acc9e5846c82cb05945f98165001e10f64348bfa885707cc5e243ff9dbe1c2c95143e9801e2f2a1ebc1f514e10f0e0f98ad6869f07b459c42fd8faa2cca0b2c00f019f21bc03c400f819e1fb417e8625001e554c0b2400f801e12f403d433383e62b4217ec00f025e21c400740fb83e62b12067c333001d00460f98ad2801f03ec00880cf24a6003c93881e11325003e07d8011019e494c0079493019e03ec22f80111a7a369400787a324a6110c2758471069e0bf4198cb3703d629ba17ec2c3038a07ac535843d14b90b0e4378b32801f033c07d845f002234f41e18da5078a320c4e392531b4e1fb49be939d1e1606dc4b98c47032e003c038898113220c2c576887e81f701ec06780fb0c4a554c3f68165aaee3b5c1e281651a62240c4c941658032264a07dc3e9178d03de81e918f0bb24682067c3d701ee0bf416192712b1e07840678b7d09420ee419840cf81ee563c21280f70586563c22f83d729ce0bf422f927102ca0ffc067817715c5033e55c8c7d0e622b0c55f84ff066a30940678fd501f62b321ffc2fd08be49c40b28b2303d22c94590840505220cd488f42c387fe563c07bc79701ee0f5c59d41b18b9e187467441678c761814a104165951e23da07bcac703461fb41eb807b197a3b5c3cb80a308da0acc5de89e713d22e7c5a28e1116ea01cc0c7840503e2299412c8bc105862efc29881b11aae03e407b816702ca26ba201c7cd0c3a203a1ebc40305fa0f5c37993830f7a1f2c7068788885331f455c81f114ad109656281e9164d0f5e1eb83ff87fe107e23e8ad487ff0ddc43787b087af0bf43f68c9905fa129cad087ed282e20ac414864f0dc21bb41ff87671cf20f5c6a489d727990f5e1eb886f0841100e20181a2882f012c3c4440388061ef43e5807b1c1a17ea201d38300f5) (q (ReplayFast.packedGroup 6 0xd561aa826b2b1e2cd44368b36878b4dcc42a435586aa0744436833086ef522c436837683cb079465740f3904203ca176c9bd0789086e007821b01b60bb2079c7e701e5123620e837687db30f443683ed1732529c5e887ab0bb64a94367447b95ae2ae4560847b158511f664f8b2488f71f9c39f4475893e10a2237cccd176d11b65378a5714da298ca168a5e88d72b444348ad688d3168c2d2852319150dfe12582490cf600741bf446788ce2ce44308b3688cf07a40994465953a20c2230ca6d03d62cd2210c42115a9117e5918aba80ef01dc5fc886917e101de4398076874f30f41d38bf688a7003c00043ed81be16ec18a95011c42535c96583ec887f12945784423834a197402987ed190a189469e8da72aa63b5c9cd874b0f0a0b7c31284ed129e0dac20c8e5107da304220ec86116dd10668d98127036d10261da84ec87ff0acc07443f58c4a382496c432babca18bc54d421f832a57cc3f686252612205c67c821e804b009427994bb031108f60ca8edf0cbe0cac6a689e2839702a40c580530c521c2c0ca8edf0cbe18946aa862b09da253c5b5804101260dac293817d132e18940c48cd71a66072c32c87910f1a1b9411e42d189460b42089c1952b82355427683c10de64e2c64d938315b20dacaca87eb08761a9417186850fba1e2438785e50e8e044a1f4c013003a0cf21ebc77123290f561b584ec879f2ea443488731a2d06c62e7885c822f068424f85cf0cbe18743f895b116ce4fb41fa8cb1022e06c20cdc74d0e8e1302060c5bb01be0304615418b8b6a0f3c30a819b03150f3e0868edf0a410f2e32b85650c0e4ac21e2c7e7092a57820d4d1570496173c0d4405b81be016a10ec00f0ce608746b643c388b625cc3c441678946506c0b3941e87831b8420e423185a608c21dcc00f07950ede00792f48273106409c43b5801e2c5a1d9c2d307a901b6036955c80531f3c014439f8bda293a1c8c7eb0b6d0c3e007830e8707003c1c04373801e4fc21b6c00f08d10dae007846e86cf003c233434f801e11aa1a6c825111d013e007804e8697003c451433d8b1e0602197c4a318b10cae0cc8da085bf17545ef417d808205f2162c00f17210afe0078366852f0ee4607427d8cbe26aa11ec60f122508c65518a4a835f1fbc96d41ab89421e520d4c7ef1c0105e611a8422822349dc11e92610655023e6029621011d02a600784ec811f195c92f808e808b157c2d7810925620734022408f85560aa460280bf0b0e19cc00a8cbf0a2d01be30b927910ad017e238932308e500a628785f0801f003c23080290f2e017c0f681a880bf003c23080290f2e17b4423805f08ca27ac5948e11011e2f14042806f17822ef405480551c2a39c4a8187e1173e0d2c5df40a9801e17b470884610c4a1f1c63f95db177d023e007846100521e5c4348873179634fc5e340858cb654dca7785b5159e043c30386370c9605241d9951a80df003c23280848053017c007806f03ea023c97981af001e044402f808f25e601bc05480288223003c02f808f25e601bc0f980c8811f01bc0fa805f001e11940888195035634fc3f28aeb00ba296c19e8a6b14da26cc0bc948f011e1c0436585c7232106ae037817790f2095a088c06f03e62b4443c806f80be003c23089eb02ee04b403792f3022201520bbc00f08c227ac02f95ed00de4bcc0d5800f08c22e7c5e587e7158e063c02a800f08c22b1c02f89eb2726350c5a28177177a01cc5e082310b2a3842118c5cd0ae214cc46086c9272d01be007846100de2f120d5d5dd00a901be007846100be01bc99d850a8223065431287c72b7e3c2c95d8179022102a608582c52bb9021e31d8f6e80bf003c043805f03da02a40d4c1a91a7e21dc59a41a990d62ce2054c05f03ea021c0d4808700be07d400781ab1a7e02a443b8a6c8153017c43b800f010e017c0fa81ab015206549848d3f08ca363c2f6846117d62e045e78b690fa20a445ec84fb09be286c89d41ab835606be4358a708357003c230849100a906a653189e52bba059643b8bb68153003c0548d3f001e1184080c87904dd02a60078461156e003c2308491187d017e00780870bda1194230805f108e27ac5d880a916ea1cbc7088b29091a07140808bcb1a7e385c5e38bc10fa22efc097872b068a26ec5de412f904612dc9734101801e17b4708846108860b7c48c895710ca2f1c31287c7121a389c63f92c302c62efc95493f7177902a60078461010e191c69f809c80bf003c230846516ba021c0ca8d8f00be04045ba8bb1052202a45208a650fa20ce40748bbf018e3d9a080c05f010e003c23085ed261202a408089eb1c222ef40978e170fa22f045df83450e5632ac301899a825f003c23080548203003c2308bc68153017c0078461013b01bc5e2405f801e119404381951b1e11843128f0b1a7e4dc40bc83b7078202a425981e300be1e9c080812f013a4ba2097cb5d13e20e7c26a83cf1a1904060ca800f1a7e18949b895bf07fd02a60ca8f0b076e18949b8800f0f8e1fc40808550810f003c2308797010e07cc054887715a502a60078ac508ca1cc455f8abd025e2b0c0b29393157603241e480a882cb21e4568412f801e36bc064c86b15ad021e00784610f2e1194096812f010e05940648bcb16ea1cbc5e38b9f08e60f240d48e170fa22f045df84090fc6) (ReplayFast.packedGroup 6 0x43e08781428497208c420411182223672035c26500d5072e41192af239e4f24097874507dd07163b98777240506ae5e28b95088a2ed20b3c44b08a22ec2099c13320d60c347db413386220c247dc411b8122211a089d19107ae464a088c779242103ce3bd87812429033602592af019a03cc381807681e7012c06693cb00a64abc38180cf88c2219422e40cd80964abc066804b00a6033a066d3cb092207a423540a9976a112c5ca407d800a0442025c00507a900c692a85bb28a61e4437492d4800b02a4002803102ce014c43e800500fa2b04ac79438800b01f4002804b279600c40b380530801012e018816700a600140258bfb063201f456a8bb9175a12343f3848b03162b642f78be517062424176404b8062059c029800500fa563c200400580fa012c00293cb0839001602580050062059c07986f300a60f0403e841d03162b64276805d2b2a0b741718c9b0f121db43878815027e079c6bd404b800a00c40b380f3270601f4ac7890329a21f2405d804b157211f4593404b8062059c00280f324e21bcca688c8500964dfc066831512064e0c3e480bb0ea229f403e81e9158a2b3456482ff159503ce018816700a609ac018816700a601f4ac794d1068501f6018816700a600140489373271609ac0b38005006202449b9938b0a1a4df4029865d2b1e36940f094d1034a13b442a893f0e2e384ca5895210fb217942f08175129e545405c80bc800b00c40b38053000a03cc56c840102ce01f40028ad901e600c4029843f2b52165c393825f091a11ec56240f38062059c029807d000a10fc2768625049618a422195a916d6253c08b887f049e21f4089886101e5044e5dd8baf05d21442002c005039600c40b3807d00a6044c0c584eb093e312c1e18597087a1bc408d813317b62eb45fd8bd117ca0c64a2841338062059c029800510fa00c40b38053000a165c018816700fa044c275849f0786312c00281cb00a604cc4308bbb175e0cc464f8390822700c40b380530396119c002c1cb0062059c03e80532b1e321457881ab2c2e21fc21e878502262eb40028ad5080a440a089d58f03961c9c0b3803100fa3214ac78053035621fc57896170fda072c1bb825f038a116412a81131641097e20883f9158509560e2845903d22afc562957b1585072e018816700fa09540e58c0884ab059c018958f03c2108a115c88b0e7217e4a09407d8062059c029807d04d60d540b341c5a21245dc12a825f04c2430c77d8d2d23c501f6018816700a609ac03e803102ce014cac781ab10fe13b4221846f04560714436840080fb00c40b3805304d613b4221803102ce014c32e958f29a221fc182807d0176187c237822b038a21b41d38b98838b0c140e243a790da2eb40028b371d6a2e8469d407d8062059c221807d00a60c14237822b074e07165fb8b3529122eac40f81c50ab50e9e2eb886d07da2eb2182c305170e104c5d5430587f2101c5cb42e997360fe45d741679af2059a0d4d4e503323b9caf987f1033216446058c3482cf01e4276800f16ca0ba4276800f0352129c578803128620dec4ff8bad17722e645fb86b5090e2e0c314816715aa0c1405d41a985d2100427682e9001e0e9c21f8b83034a4de45788b99175a06a420f8a2d10fe585cabd441f8fda350400781a526f210fc018937d012234f46d3843b09550dde3d187ad08e90ba6276800f074e06943f6941705d221bc3d8841e868710941bb948b157250b456142e989da003c0d28031074e10fc9bc8625138e34f46d39253129e134452181b7037e18540c981210956311c12583430a9e16cc174805d1ca112ae31281bf032606dc4a7800f0dee23c4171821326da05340a181890b7e28e4091401f803e0fa2250c6532bed119623280ac821f043c6b541f983f2304224acb5310d22d32248cb3910d22cca236ccc710023302210c19329890f4ea3492b486632ebc5dd957b1735044e592957b164d039e2d58e1c806335e46d5803101ce4f2c198403181ce108423683d301ce00c44ff8331022601e2236c26b07a7039cac783308587132c158411786fa11643ce881281f31b84aa440838106301a073c0a901ce00c4248846d0de64e0c07c81a1093e4fb45c981172b62496c65a80171cfd03e6073849108da00c4161886107a6044c07c449185861252236c26b058736acac780e729a200c4161955308510b0e16181eb10da2cd2161c46d14c1039e03c80e7094e2d641d340e7858607ac0734475996202ea1c8c0bb07220df221ec81101fa049c056435595ba06948a840f3966e2ee40798bac837306e46b641a98a262ee2073ca6f10de29aa067c47509d501e603c80cf087900c6073803105d607c409940e7ab1e10a4018c3550062039c5c98a7281cf00c41aa887f24a6165a018c3550c4a039c0cc8ee726421fc493a95a90062302a073c35501ce27fc0d482ef0aaa0cc20d4cbad06aa18945c184ed001e2e645dc83f906ca28b4abd8e490351039e24880e715b21252079c3f901e51256430845c8497189420c8811102634b49b940e789220d5431284ed001e0bac43e8a2d019e2dac275824b0976198c9fd81951aaa18ac19f804129622b9c05680e7127112461aa862525b22d6492984a51b4e5864276800f145a069420c949326f212443c28aee892312444378ba92af62e52248c86f16fd))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac12982bf07d202dc4c0899111a20fe42ea819304aa369424e83cf175218941a481bf1b8a05046c54255819a00641298005057e28241f480b7001e01fc038898111a2064c95485d50556002c4c883f91c4a03741018657175209541a480ad213e1c04ace87730c4a3c2c0d78a2b2142056498543ed8e6a1e221f4c21109d90f761fc84131a1d0f5e22b8451179104b6505812c83e707cc55d43cd85560d3a1e1c25308c90f061e08b4507f22e7a1e0c40b07ee2d021daca9f16390e7e1af8dcb1cce0e5c723435f86be32ec6f1435f87120e8c72a435783321e5a1a5c34b1f2e0e5c7c3434b87120e8c7c64331996255dc0c2430b8bfe183c40943018602450c1c4913486030e8c1cb912c84230014029836a81d72a641ea82bb058e259a074c00506d6006400280b701d220fc33a804d18d6003c910834b061608441748071076a244473480eb06020e7c05d833117b21c745f84331800a01c454c87ab100e38fa180c019000a003c05b80e9107e19d41a592210616244418081852ac6074a180c0e9001e069c0fe80b7000a488415780b701d2069c0078185000a493c185821105d249540388a99066252ecab1807681d300641a5830b04220ba405b800f000a01c41e180bb09d603a40d3844102d20f0418092d50ce619d4488948b094e01da180c4eb000a01c40079255060a2d7c1d383572b52083c5d482d30ee640fa074c3c301760c2c1088005001e02dc92a8071079a03a41828b5f2b520c02074c019079a0d2c15584eb000a01c418580b7001e4b540748db90ce619d49be891103a64abc57a8b0106be2c121e6c019000a01c41a5830b04220ba405b800f079a492c1eb92d501d236e433986750d424df46b8891103a60aecac7846d29150f5e002800f016e01c492a821106160f0c05d830516be369427584d307ae332c03b43d78262050c0db8a50878305a41fd8b631b720f021e1c30b000a003c05b92550be20daa182c3c31abe0c142ec8d6687870aec1638a068697001405b800f0442005c11186750696541c185821105d201c411d838115320f0c6b8430b803202dc0028db32bea0054579800f002e28340218c5107ae2d7c17784eb1896134c18543d7816e00146d9800f00e2084492b8c510d4a0ba4a67823187860f541c5823120450f566be8f688787357415d82c707163dda1e0d03105a63cd2108c019016e00141e08db32bea0054579800f002e28340218c5105d2495c749800500e213ac1ca8b5f09a6129409881430422294a1e0c3c105d2001400780b706d2033492543c1800a02dc174804d001e0dac1da80eb18e6488403882af07210ed6668839f03f90e461c88a98872b2a641c1838b06ed0da61b48395235a0e648f343a7801e24c21cac369074a0e2c8e0439187060e348d08fab057245621c1d1651f120ae489843779aba40aa1b4d06920920e3482a4355892645941658f888687003c57840b7816e0ba2198c00500e21c6c06683fb06032e8c38e8ba8816f0cc418080b7001e00141b58c2d0702496c3cf883d0caa018c002807106770ad472083a513210cc618080b7000a267c33f8c2d07050c06002800f016e0454320830109d50c665438d748603001424e9328822b00145ab40b7800a01c408a8981022a003c0028071290a26446bb838d0716390415a806315160dac05980b7107232fc16ccdc11bbe0aec6e242c185b20e541d094bf058244b216ccd070582409c1c49024848b1dcc850411589d60c64002925f00e20dac41d883905b20d0c1988115185a301434f80b5062e128c0db8285039e0c0432882450c610c066e58dbb04ba117a08ac00500e2124c08a83008663001403882d924be26d467e833106750d0e002925f1b863714672833b8ca202fc50884a305510b6619d89b506860d5416c8e391ef10d568b2838922e50d0e1658d0086773454672411587160452198cdc3148e359218cc18d136a0014038831192722a846c88c451f2e0e5c7a4430da15a43641c690ba8617050c214430998b60632182ce3b1ee10bfe3f687f109650b9e173807085db197c32842e9800a0ed403842ab800a0daa034c005055600346c7867900d20942148c1f31581095612a824880ff01fc0f081b684ab00149be809103c2038c65182510ce2487a0f7c00500e2002c27641e18032006c1f440e38516551c142405d88562b42012c02524a60784066805d00323554912862b0082494c0ca800500e22ebc5dd8bf517360d942aa82d106760a446c7911c80bb21a4424805d019a2fc40718b9503c349f403c40e3803200140ca8adf0946363c5da80710aaa0a443158d550c4a2ea41c28365244a44b41fc8ccb09aa2d349bb8a3080bb1ffc012d58f00ed008e18580199b1200940118019085a27f2011d58f0045009600c8a0510ca27f2011cda503c100666c484f500ba0064a7789030e16109c27a805d003253bc481870b06d2008c27a805d003253bc481870b181227aa011c4f500ba0064a778903099d006601289cd138600640f789ea8033006401286770d021a0c33e8d4905d1006601280191a8e10a200cc681000a008c156801901c60952174c9d703e2272a12ac00500e2006433b811d1302003c114402584aa0ba41ee80191aaa49f401242e980960952135c1a51b51095612a89c284cb135c000426189b2000212ac1f513d5) (ReplayFast.packedGroup 6 0x75212bc2571762113c5e4417382e64df2184c3c7077a4cba149c3c7196a4cba0eac65f03aa014601384c100a2160212bc455088e2ee2123cb2d03da2efa102c86b17b907466a28e1081531fc41a683f3048e023a014d225121e30d2012c25700520094298402980f2095c014927d172900a612b80cd17522b4401480bb17ea05a41fd8385031e17343f389f5000a2ed40548365091620842f7895b0002241c48589090f5e1e9407488fd122e1b6445b888d137a15ac1d684390bba33ec4278205052614ac357896a805301dc12b8029166600942978b95019a001430e80790caa1f142738c53061100a612b81d1005114c60148b328a5f01e493e825784ae2f12159c2b313450e9e15983a683730acca4f4071837201c2292c71700e100c615980308437086c03840d981b201c224bc49700e100160028070843b087403840858566021202dc05b00e10306060807087930acc1e442bd857a01c2291c2b316911486159921e8a3f0acc397451d85664d5228cce2100e11436286807083f307e403844d589aa01c228bcbed00e114565ea80708a27320403844c3898601c2263c2b3098d018e1598062865f0acc19742c585660b12288c2b319e5143e15995bc8a030acc53a44ff856631aa27ec2b318a113de1598d5a89eb0acc5af44f38566363a278c2b30f4d13be519807089d316e403844e785662772272c2b30c81137e1598c0489a70acc2694207840e01c2187c2b3061d12961598718893f0acc65b4315862a01c222fc2b32be910961598af288230acc45a43f9856649521f6c2b329450e6e15992d486db0acc1b6438385660e6a1bbc2b32ad10dae159892886cf22ec0384347a6a601c219ad42f00e10c4e2128070860b0acc73442e39aa601c2170c2b317fd0b76159947285b70acc66d42c185663232157c2b31b650ab6159932885530acc92742a3856620fa150c2b324d1097e159925e84930acc92b4213842601c2114c2b30451090e171807084770b84038422585ba01c2111c2a300e108861508070842b0acc11241ff85660aa20e4c2b3055d067e15982ac82d70854038413385660daa07bc2b306cd035606a807081b7036c03840df81be01c2014c02905f9033e18b8d12805300cc0f58a6a801b0014038800f001603340069269293e088c1109507294608ec0f2802901ee02ea006c0cf00a600cc066800d000a01c4005845f04be2a4417e40cf819a00340028071001629cc10180cf212a0fe43348b24819f003453980cd000a01c40058347019e0fe43348a76819f001403884eb001600340668a73066a07242528347040610a400780cf145a4294530836514c502ce2c380e880d30374200400d80d2011400684ea808b00140ff80e8801b312c034800f000a527c0068ad9060a01c40058243008a563c18780b319aa00cc029813306fa1164412883c8267003c997818507be074c2778411132102ce002949f00e20dec26080b319ca0cd419c8a58808b563c007800500e2002c009801d02d60b6c0cf837b0066014c2008105061e163462581dd19ca1924327804505821da40994243801a003c002949f00e20924aaa801b02d6007c1214305801e127c56c87fa86030c4c1f6400d800a30144cf80b505a2263433c93550026137c006411586024214848838d210d01a600280710016003c034926904460884a8394a3047617c433a801701760e0407bc30501ee0e0c1bb855d07320ae46af4069801e001408a8ad92b020aa46c794b3002a00840ca818100d1137e00288f52966093a059ccd5008e4d549d481810166305a26cc58d2949072e388808e803300640e540d980320362168c01905a1066e00c819a808b006402240c18032030215ec0190579090600c8240826b006409a4237803208da1dfc019077d0e4e00c839289af00646f544d580325452268c0191bd1133e00c95f08997006440a44c380321b52260c01911a112fe00c84c089770064a9041d78032075a25cc01918ad12de00c92588957006448f4495803214ea248c0191439123600c859c867b006419e4487803233da23ec019289511ee00c8e9088eb0064a01446f8032324a236c019266d119e00c954288cb00646824461803237f222ec0191525115e00c9288888b0064a3643ef80320fba21fc019268d10f600c9522885b0064371442b80323a1a213c0191cdd109600c8e50884700644ce441f8032337a20ec0191b61102600c93588173006405c440180324bf21f4c0190aad0f3e00c936e869300643ae42fb80324e3215fc01925f1095600c8f14848b00644cc41ef80324a8a0b6c0191985055600c9286822f006492840e3803225e2047c0190d09009e00c8026806700cc025c005081201c2019c04b019a00cc9be838500a613ac03f8005011e0244071937302aa32ac03b408f806602449be800501c60b549b986250e0648d427588172aee229c0c98c4d0f8a05b4a3d8317022900ce02581ef07d2023c0668b41169a012c002838516222d0c4398365169e189408b8495000a01c46d28b3d00665212099c13320fe0bec7e4408f811e13b205bc0051345023e1298005057e0fa405b82ab0cae01c400584eb001e095492f82452ad228240474245800a01c4101849d063e19041228ba907f236441b28bb4848b0d24122909e84ab006400280710556002c101800f00fe)) (q (ReplayFast.packedGroup 6 0x1944293816d0cda166c45e4059805e00a40078419000a0d3c3e1883b0f8a1ee405484590c4a01a41e784b5015605ac0bb81b30b62016411181d7021d00be014800f083200141a7883910761f140548625034e01a49b982d5037e06dca7686110326065c2d8873528f6194405d83cf096a02ac4238125078200ba05dc66d02a501661e784b5015602ec196402fa172474477995cf21fe016401741778d2e0a6a0b5ce4d1cb20e246e9410f811e009414c93fe81770f3c3e187b90d6e0e740b68025053248fa054c6250052003c002819901760d3c3dc87c510721f0c05440dd99c6566c8ba90a10712459a054d2eb000a0d3c0cc87f1001e3b9c8ec8da319a228a41f88995062e02a4192954f02a605dc0d49218817746cc09381bc805300a400287970c4a00144238dff01ba05ac1a740298052003c0028797108e1894041937d2be602446ff93870482064c121821308760624013810f029a28e405d85be8483570404b819302423602014c00504821e5c0078029101a3c2c6628420848300140ea824126fa211a120c1d50dee003c002843b04820acca5d834e84830754002834f05421bcc370880b101a1bb400780050f8a20ec41c82410b620a94012953d096a02ac423829104f50ace1098d2d0312055c91a42a58cba48fc9bc42a19016003c00287970c7a181c3058f0b02fa48d2149c293054245cc8b2838b20790a8615082a5071640fc3b8903a854b45c43b891748543459c3b8916285270a4c3ba877f20ca46f41c591e085273b0c149838b20c61de48334293a3761de48df4291854a0a6411180910c4a0a8491f819305260a440a942a59d021e0471942a1853248fc6f388bd065a202c2b342999d061e0471a42939bce09fc196429184864f0c189416b8c4a003c17d849516d605aa13dc0050f2e23c442342798342096a139cf47071a3d4a133c005108d0866a7481cd1d723b1a0e6cae1039a09cc84a4215846a0e7a104c0ad099107be5df887917ad076e0ed901321b20e9485d41db83b641841d1905283b70e841d591dc83ab00143cb41cd84f22b820e3d1ab21760e5c8ee41b9978207b4597419d801e13920bcc179011d05d60ba8823288905de3f8862527da075cabb94ed16d619cc41382230e9222f41528c5d0f1a0b7c92d82f882eb4f0401b416b833a094206ec6f308c5030e0ba8026817718940489235010614940c9847b09a901a6034800f05d22e2a034c4bd069e003c034886b173501a643b800f172e21e45ca83f5052100ae38881c8801700ac06e800b01c201a4061800f07b20db45788657017620f442b87e90d4a0b743ed40c380164bbc0158257000101a6015800b01c2214407b8ed300f500ae070807b0056084c20080dd01c202ec3f4800b005600b40d2816b0426214c25685e906fa01a408280ff004e0d1c2ea932f00ce0efc2f0818519421f6a034c00b005600b40d285e925de089406f80c280a30c745638b8b07f62e7a015c0df001603840dc8657104602ec0348853095a585c97785e900a2289c09392cb00260b5c27485cb0c8a00ac0a1865f03b618640bb862501fa071a0bbc0fd099101a60dc80dd01c202ec00588230cae037c32f8069001e4b2c2c386450c9a4c2c3fb885680d3002c411865701be082403481768373038403d40dd801603740dc41c783e62d120dccc4900860af206ec1c700161d64257810b039a035c06e81b8839b002c257811d053207220e3c1c702160b120e3c0f70216002c2578759245e071c1598b8d0016042c25783e8838f0474a2684c083730e4c31d864d001612bc08581b88187030c6f0814308fa049a0dcc2d707d105de32f876b0cda006c00a81cd0ca2182c071406982de01a408e41098e22067a05dc55f0b5e0424005865710460f2c0e681d480f337840f74051801e037c76980510835002e0708025001605dc28540518c96195c3e985872c4249fa005c0e100a206e4019807909da0014007800b07f200943b480050e5a01dc23594bb09d6061405d8c4b02d2322203cc0e100f101460dc80e10b5e04342af8565021211a46f080c300a218544ba41b9800a128c1688069065d05266af91a1058e3e12089c46d03b9044608981110efe36720a3c6790ac21022070c1b901c21462061c0d7039a030a070c5bb0372038406b814881c316ec0dc814708da071c0ee82a101c1071e2dd814901ae071a0a3c0490086051a0e3cde1064506e62dd826703720a842c182e10f2106e610a865304ce041432b8133038e06e431b8635021a03fc32f8219042e11b40138401052605cc2699383023a273c278857d28fe501c31383bf0c1a149c675828a838f099c10a86530b76071c2be82a1286649fa0e3c5bb042a195c1338133021a042c2c1827b0a460b843388673038d09ee13d87908373099c2dd83f90b0600c40dc4267842a194c18a927f068e0c5410a865324fe037c08592cb001e04745d280df023a0c542dd87110f1652dc19a421582160b6c10a8497062a037c2b092cb001e2e9408e421585b6099c00b85bb042a1a843c842678b76041426080ff04ce009a16dd501077a043408580ff020a16ec1a68439001e00b410c821705b6009c08e84f1089e1db40478155022e4bbc1bc83090f41113e36e92c8887316ec01887911a5a14321e3c005069d0ef62dd8c9a869b03fc082870f0e1a) (q (ReplayFast.packedGroup 6 0xa8214dc2af19c9083e14d820e838f01a42e481c6858b12d40558ddc85832e7c1168b74857b20ec1e7931f10720ae6336813285670f5c0e242af855e3a8c647849305a60e2c71142af85960b347c9838906a908ce1d1838d04650a9615283a5071645a2152d041071a40ba150c149074a3574811429d95320e444b382bb1ade0f5214dc29b1f1a0e2c7cb429b874a0e647c341cf816601a40e7829d1aba0aec14d8faa853b02cc0e780691abe3cbc14dc3a51531073e03482b905a60e148ac829b2056148433a8a99071a073c898429b874a44fa088c1110049001e0038854853302fc759429388ce3782139c1f514d908e643c850a8263050c098823903da09ca07cc62501f10a468a68edd0a5a453a145c35106a62992063ca65018e2efa13dc27b16890a0631b863919f2045e08b89cf02aa215213dc1f514b109de2038b9e84eb09d4205840f07ee318213ac3dd18d20ff462f423984722aba139c23914f509a611c8a7084c71a3434586892415097612e847718661224687425d88ee346a129cd2d102d065e0cb8711056d092e2268bb0847321ac532823910920baa11cc24b1bae08e2125c00504960004025844b14c5092e00680051092219443480cd004a29b424a93830de6010c20b42418e221e2211cc86514d904260848241047235841d28d84849300140964241821236dc1d28e9e84730b4c0848dad074a390a054c0a906963d22119d0a51b920022118c853261d082e1f287fc839f0eec8ec40ed86d60ddc07681fe838b07145c5404b838a012c5c541cb8b7a3af20e2c879172a01a4438886b10ee2e645cd8b971c12106a0dfc507245a121428487bf0ac2023a0decedf1bc211f2044c0890801051e339814680fb127403e41a98066288202dc5bb00b5069e27584c8832f52bc15b4125881e0492080c4bd0201061e1d3822482fb195412541779302054a0b5c823087a51d43cd8e0c82cf094c587414f801e130a02fc05f08fd04ce18f814e82571fcc131411989f625044a98d9b251d0456227876c81af11e45ba40b38266010e41d80c50086117c00a800f07f213f42128069055e092407b839501ae097c05940c58266010c22f8015001e13f403482af049204641ca4043818a04cc095845f002a0e0c4df842500d20abc06b8167256e010c13f82c105260092021c12b08be1094021811482cf04ac22f8043002a1094aba8317022b0454145412b88be005408c845f002a003c80c81c8823355d40e482ef02310316062800f09fa01a415786a5049208c2092c3f71755046641d845f002a0e0c00b800f0e2a30bc2738c0d01ee0c1c0e741159076117c00a84250f72035c20f871505ae03a407b40c588be005400784fd15320e0c18c8109018a04cc41d825f0ca104266b98c951cc1035e25c86f302121e22062c0f708be005c00a80c503fe2b640e740c5801e13f454c40b98d6e072a058c1671712111c5c540af881e01ae1fe8b9e80cb103c2068ad2806b12a41614009806a0c341c2838f06be06340048065006a124a032c06503c201ac4da948480d7035c2bd8575098252140ac806787061942032c51d07fe33440fe85790941002601a90b112721e041c780c5015208ec08a8939189e063401a90b5070a0194857800904ba09d48378ec505020c32004c38f0476045449c90b521621a44004906f00ce0bdc17a90b31f7a05fc186406782ee22244799298801342c438482f102ee261c444925d24f623cc14e835900120fdc1194065a1621c243488277100a04ac859806520de0bc403586ad16f5019636490b100ca049403387d71f79019e09d828d0bc5019636490b102d61b5c2948177130e49ec0578fbd01620c9c2f180650172079c0338119051a000c0be83eb264905de8588005246220b41a7416b8e1225ec4be927b12e202bc3928fbd0ad617d2095c2770e121a4417b818712f625f44b7927b12e223cc057872506b63ef42b581250be903160628153006a42c485a893902d604ac8598177215e065c0d4888911e604dc0d341a98e0e42d4348818d0e4a0ecc2b590ab16b60c320d3c36106ba094c12e830320de567c7de419789b624e20bbc18712de23cc26d82770ddd04ae0b5803502ee42d48578805127209dc3888005031a0e1440884dd18d2348c14682870f220c8418d82b11f7a07f40958091155505de0b58939006a42d40c6838509ba200c0bb8785061905de0028d2306621fb4012416b927200d43c090b0806b291401a8781127100d60bb80a902d629141c483a322d204dc34a8269006a08e20bbc38f02d600141a783a3071205ac1c78a45127208ec08a826902ee065c3848695105a1e0439141978d2a261c4c5927b24c602bca6f8feb28d23bba0bbc38f02d6291411d8115127209a40028389074615ac1a7882d0d0e261c4c5927b24c602bc1058feb236e26148dc416b87120e8c49c82cd238102ee41e85e90caa018a054c34b04e5016625883cf096900be054802f0176238402c40bb805e00a40078419000a0d3c3e1883910761f1405484590c4a01a4a76937f0c12183c71384b7096a02ac2d8923f0ca234e44238715040e1e1c0e2802480b300bc014800f083200141a7883910761f1405484590c4a01a44058059096212040b58177036616c442392a9021e269c05d410f9baa393c1c48e5a817706cc312817d035e) (ReplayFast.packedGroup 6 0x204c21d94bb001e334441d8625246a0b549b886110052010c0bb85b100cd039e98f83cd01d6039c3f695a127de065c246837115e103ae075931f00f503ae002834301cf000498f84e304ad019e12f806681cb12942bf40e38776545a013c02706d1020e05980e300d100d601a861f0105038e1078187039d037e7c891db23ae221c89e404d809a05da06cc069074a40e2069cef71bca3b1a03cc19502163b7c03c8142812b02541c840bd84ba1eac6858c30812b03ac54c829d071a0b4c0a44065966207b45e1402b965607b45de402784e20aec6b8400b80ca03fc082802b0426009c2ea84ad03b22144253810d1942197c00583cd017a363441d8185265e0df49c187e880cb129c07b802b094e02c4000402b8056019400781968057019400784af286200ac0a78221063611f4142402b856e04a405a802a81034cb425681a101c5019601683b7042e111412b845280bf00341e6401180be003c1e680692ac606140088bc7158e1104708405f8022003c22c87a300d201941e68443178e2b1c5cf8365012a017c9fc890711fa0ec42a2843d0f1100e607b87a300d2003c22186c9027200741008011178e2e7c5638809135223f41d783651761004643b8010803b00140408bc7079a02045db801d001e00e412d95631b46069467c806903da040459a92f1190e2e041289225175655ec5a7810f12720d04536408180720f34007825b034a17a467c9563003a0204643922510ee0014034800f190e02bc6688da3034a025497882511826030c087893914ca486409b80a881870b045a24081800a020442340b985e62ca2040c039079a096cab180050102026c5e14081800a0204080809590e62f12040c0690d921eac00e8163079a00e4007825b034a17a400282470bbe1b644d493b72ac633440c28da319f218cc10a8e1701021e343a9876b0246054c0a592d103f238a40da852705be49246a58231055d020600781a50d921e142de8cab275e462443b8d088073001402a80b9079a20e40028cf90186020491589a5108e02541428dbd007102061e6883b003a013c32e8839244628443288cf90d3a001400780d30dfe211c0028e1701be15a4aeb8c2f025e020401a879681a708ec002842b01a616f406f95d70f19034e5088cf90cba013c023800f01ca06fc09a8147030a274c3a9806f1c05030e00e80b9009e0f3441d88390cba488c67c80470d3a003c26b846d0186034c37f842b01ce03940df80d8825701a45318a5914c255ec52e40e78b7a4c246fb818481a7013c41d88390cba488c007804708da1a7426b8c870476243c37a843b01ce48640878df709a204f4069410f9b4632b40c240e789ae48ec18a8135087a0366a3d81452671030e00e80b9009e0f3441d88390cba488c007804708da1a7426b8c8719f208ec91589a5054a030c072813501b2039c3ab89d326190366023800f01b2043a061d309012a163465140b9879a20e441d869d003a003c06186490c8619340ac81210b0e054c14c8a1104b633e405c8c8709ae185c309876b25ce07642d4812b24562694ae0858d1966328a095c1530ed60074002878d02561bfc2de854926e604b2095c00f0dea1704292833c821f4c2c3f485cf0fb5030e00e890f000a01a40a980c30bfe197c308865d0c1e18f40878ccf07e60fc4081831702cd043e32e865f02c212d408740c3879a096c41c883b0d3a02e430481c102a902e66558007017219b4095403582f6030a00ec3cd04b601a400e818d001e00d40f6810110ee2cd4643837d0f3a32ac3c281da813721dc5f54035803a096cab18e11000a2f1c00e8215000a09e412d88230bd233e4ab1865d00d2063400786c908822b1c4398bc5006a211c643837d03b619d433f879d0a7210fc2e04035931214d4150401d8d3a003c0dd929f0f3620ec41c837d003a197467c8179275d007600281bb0d3a003c3cd837d0fb64ab43cb81bb09361a74007929f10761e6c1be87db046a0e040ae8017004220e432f8035052e054c00e809b0c3654c42f593ff0d6643544d0878d041609f204dc6ff0e021adc4f08575058e039200ec1bb0d3a003c94f883b0f360df424d865f0fb608d41c0815d255a008401a815310720a5c00b801d057217ac30d81df02be026a0efc00f0f360e040ae837d09360a141f181de857315dc3ef94ad0a6e0f9c14241bb800a06ec02a425b800a01520ddc06919ca3a8c3c0800504de0f1c41d800f034a197434e848d04b6054c0dd878d0ea61d1416482b88377096c0a9869d001e12341e3883b034a1974002878510aa07dc30186170fe6055414c87db04461c542f5812f197e14fc0ec932f262206ec096847d0285096e1e3883b001e069412d8c2f0e8a37dc42a8e0f1aa1096e34e800f00d206940aa88550f0a411a114c0912849002600483890619012602486a1045106660dd819904b50b36009801b003a0dec1c084ab24890b2e84a895520610a669118298858f197c32886790d7632742b442998532054a0afc65f0042057c01a8d8302a503660ac956101060362157c06b00be3772152c6230c360612119c4b5058a02ac11980090712435a10ac069001e085213cc069031a003c13c406580ca2f1c20a8ac684f3096c13c835680d704940358bc685432f1c70887ab0419083e1b4820f05a609c61528270839f02cc0348a99039e)))) (q (q (ReplayFast.packedGroup 6 0x6c0ca803b82de078c18f8bee8037006c0208021044a00ec05680a88077006c0208021000e0894002803a8037010401a816f06361dac00d8015086e020404f40a9804200141da409f800e0084112800502360a3201ac00700120084112801d000e002401080050f1200d413740418042001c00482250039001e01083cd01520104007809f190e197c003811126f605bc3b582bd017e0dd2003c021079a02a43368041001e027c64388230cbe089411d800502720074003883b015602dc42a81f70f1200d430187f702020f0caca8c66816f05bc09981ad1c56398472e8ded1b260b946b940ab90464b9c42b876b0c120a62054c021079a010404f8225095e1f94991933b25ce150c00e80ad050e069a04fc021011b0014044c04300a9021e01080050f12019a020c02103a900d64f6878301e5008607b8041006a00840598069001e00bc14d807d819a1162020c03500420024007806904be0f3402f83df0c66021c9c18811030a03a437686e10212102201ac00f09d602dc339839b09be0084ad4819d062e097c05a8383079a017c1ef8045008220ec1428287296e0392010c3cd00be003c27580350cae022404f807d0042023492d851110790236034800f0622023414d407d879a00d432b825f00be13ac04f8587001e02242698069070607fc03e81c90bd20674339867f0fb6179c14d409f801e0f3432b808904be02d44cf949b09be0e0c33986790cfe0c5c2f48287050a1f6c252878d2b8a48aa044c25f07f20b5c2c380b5060900d61e684eb09a6017c12f80e9008a014c01a8089093a128c18f819d0f121e3437486dd0dea0afc2e0865b0b52181c04f84ff0105027e1e68069001e0c4414d883b0cc102261e6800f098a0ab41bb84f5185e010201ac3cd008a01a400785cf0caa00d415684f519fa03b201ac3cd0caa03a4029804509d6017c034849d09460c7c0ce87890dd21b7415f883d07de0314153829b006a10a2024c005001e01244084079977e2f1ca958e10808301a40c6800f01760c4201dc84701220a22003c111003a08ec0028069001e0f34319808700f20104044818d06f60df401086750cfe1e7441282b1000e019c3c48151063e0c6c01d8287013302b41da4089842a01a40079225036a06cc49c80a909c204dc532809103c24afc0568b44808300143cb8079079a021c319821502220074002800f01320a1c044818503fa32cc020865505260b0a044c069031a04b42818088813301e41e68087022200740028069001e02640c6812d06f60b341be8021002e027c33a867f0f3a2094a1382b1000e30fa04cc005001e06142c684d90082558c04c942700cd01e61e680870c660854088801d04760014034800f051a09d40558079017a06140fe8655025a05c416140bd851a01a416582190b4d02ae0028069003a0a3413a823b01a202ac06784c8815700140348275001e02f4912945d015631ba05ec00500d209d400e82c512723774ab184cd017a53a426440d180d2003c25884811bba48946374079879a021c11d800f032a034403c81a9034a2fbc1e240d1800a01a4088801d051a09d400783cd01a20dec912837d0042086433f879d020637ec15840d1879a0014034801d051a09d449c8005001e015428281a51bf64bcc31684d70bd2171406881c682230014007804315e206943f69379079a05bc18f8087096235fc409404380860f7c1e640c9801204b2021c009025a0324033800d03162f0407b80c903a201d403480090a8a019c0608d4300860cac5de40c980d20024064840d03a205a4007818509c240c2087c24b17910436120811c821709dc5a24105815a03c401287910f12081c18d843681e3215c4c78caa805f00240078e1b079900a633a867b0df900363cb8009879a0024006802f001e00a407881950c4a1e6c2a040ff801e1162067c0cf02a5015e02b817681e303fc07880330052003c0d283cd005e382410f40ff81e200cc31280ff005e06a420e8159265d03fe0788033047a00ba07cc177290a2644280838905b103c607886250012017c9b8802e81e3002402f83cd005e03c46aa402f805203dc01740f1832a197c014883910761f140078009024e189402094b1031206bc0ac8de102da19440a387150bea05da046c02119a2048451c402980520f32033c2390049010e1028bbe805300240068c350c4a003c03492d9061655dc40887eb1c4e154c90e8239004a091431d8029035208ca014c00f102200243128c352aee1fac713855300d2487496c800d127200a4136828b004900a6abb87eb186a003c31280091022389c90e80690aa624e400680290fde09143728cd303ae195c668921902ee088c28240298012003407b400980124004004804301ee3554014404380660014004862500d2003c05983cd1072066478581b71c6e0a6c308808d0a1e03c2004c04326e60f3402187eb001e1fc490e860f01f201a40488097011a019c9c188110dda0a0c24381c70b920022033c7ed0c1e1824007880b0f8a20ec0b6818902b248fc0a387890b920442021c3cd2b6e1894409843b271603e400794bb107605b441c8cd1008651ec027804708c2056491a809104524ac42b085c70afd010e3128813107203e4007816d107656dc21d94bb2716010c048808d04a654fca58818902ee03a40ac871505da211a021d5b70c4a) (q (ReplayFast.packedGroup 6 0xf341f7801f0ea250543958005190e008c018887704e500c6014801b040201a42218bc7173e299406b8473178238445d887ab06ca0ebc47d8905128e17dc9144023803e001400c800f190e00a400987890e8a06943a583cd07de1d44a0a872b0f22006c121876f01c216f40a180ef03ce008c5e38bc11c2200be5df83451779008e00d86a70402001c034800f0886026c0b28877291227ec5c08be317562f3c5ec89f9284613ec4a484e111fa45848c690ed224a0ebc7728263045a08bc14a87a52685006600f825a8027007c00d800f003209fcac18013060226549e0825a8033006c350801f001e008c00c87d9185e1f6c77288390f32096c2328027803e0014003800f004e321c014803110ee52240178b80806300a40038069173e2dd45d88365005f456c87c82f1225900a60358068804f007c002940b07e601bc3cb4019803e096c00781a519f2008c00f8005079a00640b58cab26e600e2011c01b0d42003c011802728ca089c36e84870799008e00f800500aa008c00f800500d2003c0148125190e0072014c01b001e1a8400381a5079a20f414084bb01c61e14a7d86a7003e008c12180050ede00a45e38803242644647d39155174e4822014c0d9232d008e1e6801b0d42003c00f802304b60694121876f000e53ec41e86a705021e1489e910301be0bc48b740238046009e1e6801b0d42003c32a9241107a154c36e82be8047006c350801f000a003ca3282270dba008c24380a48047558c1e64021800e40c481390511e6a41547d982f5110d007e00d80b3000e01a407b801f0106009c007801b042213da00fc0f7001e006c1fc84ff093e1e4400f8df3006600c4154401f803602cc1518675001e001c03491d90129007643b83d0803700dc0118035000a001c00780290036010c0338103003a1e443c480ad02a6081c361804701aa007c19e824f049a056c1928052803700d400d8029005e007400781a50cba008c002800702a6013c1e69563030a368c0108193099201140564029806e00d4002800700521e5c004801d007e019c3c88207036d00fe01a801b000a00a43cb8009003a0f34034818d0046389c940803f07c6026201fd281195600d400e8023000a585c1044029879a006c034818d004600d4002800f007e19d40448c8709ae5844020881125b21884014845703b50106011803500f900fe01b8035000a001c007837d0702321c0218067003a015c6f04037807e00dc01a825a806f00dc00d94fb079900fe01a8005019100de01b8023003600d40028069001e00fc026802f003a50540208c8704ea068cb0892250256304c0fa80c2809b00d4046403f806a0014096800900aa00d4002801b025a00240118847099200740078069031a321c01b941506fe02b201bc01b006a00140038069001e019c01b818d108e321c1bd8afd02a500de01a800500ce006c003800f005e00dcab18cd12432054a017c00f0fda0cc2011c01b006a008c00e92c300121bb40028007001e01a402187ed034a0cc40c6812d0f2e321c26b83cd02a655542f4828528d206f2011c28d006a001400d80231022017a011c01b102200d400280070f12054c1438791007e05fc030820704ce01542418080803700d40028007005e0074011804d051a054c09d80d5003501360268035005e01f600284c9003a02b2026c07d005e00d4002804d006e20e40118067001e58443fc8c8701e201fc3cb407d805e00d4002804d099200dc41c802300ce0074003806902ea02b413a807d040e018424c94ab0fee041203ec1cd01a5014e21195ed0f2e4dcc1f8404d806a00bc12d83cd107620e401a8023000e054c06a802f003a1e243c885b50b76575c103828d01b60014007865d282a1d2c0b58297009a1fe44a88237049a368c050404d804600d4017801d000e1e44103828d0f12001422d82088047008c020c03504cd008e011804d008200d4017801d000a003c0ca81a5190e014c20b805f82020272029c035000e50543f284af02a60a1c1468859007e047c11f922f099d008e01a800504f601340178035000a01a4011840b07ba104c4a88a78804700bc01a800500a6008c53681f5178d014e0268041006a00bc00e8005001e180c30f87d92502211c25784ad2c2202b2011c04d008200d4002800f00d2211c643802310ee0f3407f8b9f095e030c5d883652c2243e2026c035005e096a022c0f10c061fe495f4041806a092201ecf59220215b4883402f801200d4002806900860f34704802f00823a8c672878100790106002800f08b2321c3cb4035800e003c03480f700be0f342758041008a0c3c01a88391322013415a8047009e00bc48780f90066014c0c281812ac21f3c3df85e10bce10b40d88157222e13c40a081dd0afe522c17e863f082a03740e98a3510a65502026c00701ee00d44c88069001e0e2c03e9484806b001c034833b00820f340038069001e02ec01a828e8083001c0bb4035904a4762010c007001e51ec0268188803702440fd847c800f001c00d8021032a01040544021806a006c010823b000a0104043816f026100d604f80350036001c0048021044a0074056836f010d027e00380090042089400e80070036027c0ca80a98076021a04fc01b000e00240108225047600144238091028605bc00e8086806b008400280070012040c00dc007006a) (ReplayFast.packedGroup 6 0x440d1406b8022147a033c01100e90156008805480bf00442a2405b80222ec2023c011173d00fe0088bca806f00442594035802212c200bc05b00ee004400c8f6b00b61f0c0198009000e005c093828300ce05440538252802f3dac0208071001e005c37985fb000a045200bc0110012350c7b58041007e00643e2805b030a1f0c3d1804b0076089c00b80370d92496c01a8047041900de002878901fa1b0c01b405b8012016c7b584190031016e379800503ad013e0088b28809b1e8c00c402da612000a013c10705c5008631b864b0041007e0088753278232ac9798029282a007c3fb8637004e023c11181168007002c00880790346004403c806d005a01f45cf80030076003402f80230fda01240518ac708e6030c202818f00e607c4532825900f6000402d804f11821564026893702324b7470886c90805013648283e107b617cc218402d802201e40354003802201e4035801100f201f404084af001a000412b80030106086c016804d010a0f4c0214085802201f403c8de10772060c65e81a2810700b42e880910c060a3495a817303f2109c37d408180f20202001c0790006020600880e70345000e00880790002095c016800d095e068c02486f3000639fc0028cf102ed01f6006807900f901fe008800b178d01f600886a3034501e60068069802201e40058069178d01e601787ff00be008c03e80790136384203ec02b10ee018203cc87700221ffc97991cf08e600ac5cf87e300fa071403c87ab12a61b640198905128e26a42f793b7158e1b2460b946701de293403d407d80fa1d2c3a28475003101f60088373239e2e7c27d92f3104632ac00c80330052185c3fb87a30c6e045c2ed89530db2251c4d481dd09e61b3c0778b45149a2f0470b8513025901ee0088bc080db00445e4406380222b1a02fc01100162ec2011c00b004501062da80410f1900ee008826d001a00ec0f9803b059e01265d98070807700445a2403180222dd2011c0111779003e008803100761b6c0078009002602d4024801307060004011805e801f00c4004800f002200c401d86db0092012c2288000801f004401d86f126ca1b24007803100e2012c5a28bbf177a01b41ff8203000201d42a68e1100c613ec808808507520832036c011006200ec36d804980d601241118036801f000437980110f121d3c3a48037001d00c6018803b8f121d3c3a4803700d900c600880310de61b6c01d8223006e01aa018c03100be0002018c019097200c203bc011025901c6034806d802201ae007800080d3382400c4067800a12da032c9230e961d1412a406180222efa02dc01100b5017e00882b280bb0044423405b84ae0002006c01100160274008805b001a006202dc01100f501660088bc480af00443cb4005800a0432029c005032d014600284c6809f0014277404d800a0d9a024c00505cd011e0028264808b00140384043800a0d8a020c005033500fe002805a8077001428b4039800a145201bc005097d00d60028386806700143a14031800a1042017c0052c0100ae00292ee8053001473d4027800a2322011c0051da500860028842803f20a46f8401d866e042c5e3401b800a04a415b8197016a01b200cc0050835004e00282b6802300142764001800a0002007c5630892043a006c00500ce000407587c7035621e4007800d00b22ca40f4845d158d003e00280670f8e208c9bc87b90f860d2400080eb146a06ac43c8bb1038602e42178433095a1164002806701d612b4977817d10464de4007812d0b8a065401d912e801f003c0ca8c17194200ec2f180c321c1003e00781c4801b00143e3800100ce03ac0be81c5035621e45d884ad173e0d9422c800d001f0614194805120850036002800100ce05f407587c710464de43dc87c3069228d497781ef038a06ac43c8bb116ea2f042568459173e0d942ac8e110b9a065401d821f14ca17142c9912f129210d44b1400b800a0982004c0050251001e08e80058022001c0338011000e01dc00d80050166012400d80b30012020a003c00f034a006c00380050166004407485e90555002627f8810800f004c00480f701ce003c0d29379001a321c25783cd1b1a006400d812d00a211c41218201000e01a422188791c222e7c5d8832906ca503c1d687a311f620f4482863707b6030c00584ca8033004402e400d801a004e02f8011802600441e6401380460062008c01f00460074007801b002634b43c4872b0f22090c002876f034a50543a587450ea2321c1f78029004e53eca698021006239f40b2801110ee025ca4481e5150a456a013c00f0036004c69687890e8a06943a583ef282a032c01186a51dca05540134021801e321c014801b1a5a01a4237813f030a00842a2801102c9008e007801b002634b400f800500860f347048810803b003c00d80131a5a1e2401187510e8a1d2c0d2801d00121cac3c8801f000a211c04985bb048e068c1e881b900560fbc1a28064804700740048018803b007c0ea40138026007c0028043079a382400e80090036090c505814d08ae204200ec013001e007c0028043034a4de4395826b00122b1c1e68491139236342474013803e001400780130f221e243958019034a1d2c3a28751079a0fbc011801d178e2ca40dc8e1103d629942de9397005d008e009878900321d1400781a50e96))) (q (ReplayFast.packedGroup 5 0x2c0388033003e000401c86f319362d9c0a0813d002200dc08982910122013c030805b006201ec01f84350455001e26f84fd00250016006801b0006005c00c83b7000e002400783ed00a21bcc00a8005033d007e00d8003076e0034312801d003220343c880330c0a000403e8017027a077402b401d801a006c00e800f00ba01c4001801f0066005c0108077182e4c9403c80372716387c990402180ba000c019800d00360074007807100ee4fb401b9324803f000403e801d80360edc001401b803a015400d807f001a000c43b802b010e0ffc01481eb009e4bcc018806b06720f247b3401d801a01543b7807f10ee009200dc00b0006003402a801f006a00bc015807f004200643b7801b0d4a00744e7815519561cac03d8e1100c20d140118027010600940144027904600643528021139e0554655802700961cac017801f00fe508c4a689591502058c02f806f25350076006805500fe1dbc00e802500b90076001800d00aa007c00d802b1b7200743b5802f00321a940138cd10e8a0114025816f0d4e00d403f876f00d2473c016803100f61bd4040802901ea33b402f8fb2803b0034001802b005e1a9c41193af00ea1e2403480610dea00744b9808f0079006e001800d00aa007c01a802f005600643b780470036010c029829f195601d43c6860300d200b4018807b0a921bd40148b550f5203d461d803b011e0cfc7e540358042490c3a889770ff24b9c034801f0069000e0018072808f505402987888007003403380470fda3b5c0014047801a012403340038006015a014c26900ba003404280030052124402c402994de21c4042402580521fe43ff8025008e008c039802b005e32ac92180611c221cac1a2807a808f2544a72805680530094016805700c600ac017804f00c2011c70887e3032200a401185bd0c46024c00c87a3269a1b2437a804d011a4bfa026c6230bb6177c27c8163187100a60178e110052254c026928e805300bc70885cd12be4a2c28d807b27a618dc014406390da01b2016c003005a12bc01280650116023c01d80470b7a4c240318405012a25cc8814095811e440c22d878e811732440124065805a12bc012808b012a08742de8097013201940394099839601ca04bc0270f19025604a84470001022e0458024812b4c2407d408b80e2016643b807e805b009424680250b7a1b9c0458400804b01641998095166600b4012409583da0162008c01108fd0076008801c8123004405c408f8022030a046c01102150226008820c810f0044063408580222992041c01101ad020600880ae80fb0044058407980220bfa03ac011025d01be008806e80e7) (q (ReplayFast.packedGroup 1 0x1f143e187b9001e002c00380c1008203540008aa50f121b2404440018036000c1db8005003a003400c800f000e035406d804101821f146a193910046) (ReplayFast.packedGroup 0 0xa003400e801b000600641db8d430f46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37945 : (runProg 6 (evenMask 217) (s37945,get4 s37945 0) p37945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h81 h88 h92 h93 h112 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3063 64),(R Z7160 u40 40),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4185 u14 14) u78 78),(R Z7805 u40 40),Z883⟩,⟨Z1419,(R Z5197 u93 93),Z1419,Z1419⟩,⟨(R u107 Z2228 107),(R Z6402 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z173,Z3322,Z7409,Z173⟩,⟨Z1025,Z4790,Z1025,Z1025⟩,⟨Z1580,Z5418,Z1580,Z1580⟩,⟨(R u113 Z2516 113),(R Z6614 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z3569,(R Z7524 u92 92),Z329⟩,⟨Z1157,(R Z4991 u93 93),Z1157,Z1157⟩,⟨Z1754,Z5640,Z1754,Z1754⟩,⟨Z2679,(R Z6850 u40 40),Z2679,Z2679⟩⟩,⟨⟨(R Z506 u78 78),Z3797,(R (R Z7656 u88 88) u118 118),(R Z506 u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5112 u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z1991,(R Z6088 u118 118),Z1991,Z1991⟩,⟨(R u64 Z2855 64),(R (R Z6978 u88 88) u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3121 45),Z7212,(R u65 Z28 65)⟩,⟨(R Z930 u81 81),Z4348,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1437,(R Z5247 u93 93),Z1437,Z1437⟩,⟨(R u107 Z2276 107),Z6438,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z192,Z3376,(R Z7431 u88 88),Z192⟩,⟨Z1071,Z4828,Z1071,Z1071⟩,⟨Z1605,Z5447,Z1605,Z1605⟩,⟨(R u113 Z2552 113),(R Z6696 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z351,Z3601,(R Z7569 u88 88),Z351⟩,⟨Z1190,(R (R Z5059 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u107 Z1819 107),Z5764,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2755,Z6890,Z2755,Z2755⟩⟩,⟨⟨(R u107 Z557 107),Z3843,(R (R Z7683 u88 88) u118 118),(R u107 Z557 107)⟩,⟨Z1321,(R (R Z5129 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2043,Z6152,Z2043,Z2043⟩,⟨Z2942,Z7006,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3207 u128 128),(R Z7236 u88 88),(R u65 Z63 65)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1492,(R Z5316 u93 93),Z1492,Z1492⟩,⟨(R u109 Z2320 109),(R Z6484 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3467,(R Z7450 u92 92),(R u65 Z239 65)⟩,⟨Z1102,(R (R Z4908 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1627,Z5515,Z1627,Z1627⟩,⟨(R u113 Z2613 113),Z6779,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z392,Z3671,(R Z7594 u92 92),Z392⟩,⟨Z1209,(R (R Z5076 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1876,Z5960,Z1876,Z1876⟩,⟨Z2811,Z6932,Z2811,Z2811⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3885,(R Z7728 u118 118),(R (R Z617 u80 80) u92 92)⟩,⟨Z1350,(R (R Z5150 u14 14) u78 78),Z1350,Z1350⟩,⟨(R Z2097 u112 112),Z6300,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2979,Z7073,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R u48 Z3267 48) 64),(R Z7281 u40 40),(R u65 Z117 65)⟩,⟨Z996,(R (R Z4756 u14 14) u78 78),Z996,Z996⟩,⟨Z1558,Z5360,Z1558,Z1558⟩,⟨(R u49 Z2490 49),(R (R Z6554 u92 92) u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3521,Z7490,Z292⟩,⟨Z1129,Z4949,Z1129,Z1129⟩,⟨(R u64 (R u16 Z1645 16) 64),Z5571,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2663,(R (R Z6819 u88 88) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z455,Z3718,(R Z7636 u88 88),Z455⟩,⟨Z1227,(R (R Z5094 u14 14) u78 78),Z1227,Z1227⟩,⟨(R u109 Z1924 109),Z6034,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2833,(R Z6955 u118 118),Z2833,Z2833⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4140 u14 14) u78 78),(R Z7760 u92 92),(R Z774 u80 80)⟩,⟨Z1385,(R (R Z5174 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2197,Z6340,Z2197,Z2197⟩,⟨Z2999,(R (R Z7114 u88 88) u118 118),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3076 u44 44),(R Z7190 u88 88),(R u1 Z8 1)⟩,⟨Z905,Z4207,(R Z7821 u40 40),Z905⟩,⟨Z1423,Z5209,Z1423,Z1423⟩,⟨(R u107 Z2233 107),(R Z6410 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z179,Z3328,Z7414,Z179⟩,⟨(R Z1038 u88 88),Z4799,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1584,Z5425,Z1584,Z1584⟩,⟨(R u49 Z2523 49),(R Z6632 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z333,Z3575,(R Z7529 u92 92),Z333⟩,⟨Z1161,(R Z5002 u93 93),Z1161,Z1161⟩,⟨Z1771,Z5663,Z1771,Z1771⟩,⟨(R u49 Z2688 49),Z6854,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3811,(R (R Z7663 u88 88) u118 118),(R Z510 u78 78)⟩,⟨Z1309,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1309,Z1309⟩,⟨(R Z1995 u118 118),Z6112,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R Z6988 u118 118),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u109 Z3143 109),(R Z7221 u40 40),Z35⟩,⟨(R Z934 u81 81),Z4400,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1469,Z5257,Z1469,Z1469⟩,⟨(R u45 Z2306 45),(R Z6452 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3385,Z7436,(R u1 Z199 1)⟩,⟨(R (R Z1089 u81 81) u93 93),Z4864,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1615,(R Z5460 u93 93),Z1615,Z1615⟩,⟨Z2575,Z6722,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z355 16),Z3620,(R (R Z7574 u88 88) u118 118),(R u16 Z355 16)⟩,⟨Z1194,(R (R Z5063 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1837,Z5786,Z1837,Z1837⟩,⟨Z2760,Z6898,Z2760,Z2760⟩⟩,⟨⟨(R u16 Z576 16),Z3859,(R Z7690 u92 92),(R u16 Z576 16)⟩,⟨Z1326,(R (R Z5134 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2048,Z6182,Z2048,Z2048⟩,⟨Z2959,(R Z7031 u118 118),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3211,(R Z7244 u118 118),(R u65 Z67 65)⟩,⟨(R Z983 u81 81),Z4716,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1523,Z5327,Z1523,Z1523⟩,⟨(R u109 Z2324 109),(R Z6496 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z266,Z3491,(R Z7455 u40 40),Z266⟩,⟨Z1106,(R (R Z4912 u14 14) u78 78),Z1106,Z1106⟩,⟨(R u64 Z1632 64),Z5522,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2628,Z6784,Z2628,Z2628⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3682,(R Z7601 u118 118),(R (R Z403 u80 80) u88 88)⟩,⟨Z1214,(R (R Z5081 u14 14) u78 78),Z1214,Z1214⟩,⟨Z1882,Z5980,Z1882,Z1882⟩,⟨Z2817,(R Z6936 u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u45 Z638 45),Z4012,(R Z7736 u92 92),(R u45 Z638 45)⟩,⟨(R Z1354 u92 92),(R (R Z5155 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2101 u112 112),Z6308,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2986,Z7079,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u48 Z3272 48) 64),(R Z7288 u118 118),(R u65 Z128 65)⟩,⟨Z1000,(R (R Z4762 u14 14) u78 78),Z1000,Z1000⟩,⟨(R Z1567 u93 93),Z5379,(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u49 Z2496 49),(R Z6564 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3540,(R (R Z7502 u88 88) u92 92),(R Z297 u78 78)⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z4955 u93 93),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5585,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2667,(R Z6824 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z475,Z3733,(R Z7641 u88 88),Z475⟩,⟨Z1266,(R (R Z5099 u14 14) u78 78),Z1266,Z1266⟩,⟨Z1939,Z6048,Z1939,Z1939⟩,⟨Z2837,Z6960,Z2837,Z2837⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (R Z4151 u14 14) u78 78),(R Z7770 u40 40),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1403,(R (R Z5179 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2202,Z6352,Z2202,Z2202⟩,⟨(R u43 Z3019 43),Z7125,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3100 u92 92) u128 128),Z7195,(R u1 Z18 1)⟩,⟨Z920,Z4248,(R (R Z7837 u40 40) u118 118),Z920⟩,⟨Z1427,Z5218,Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z6420,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z184,Z3352,Z7421,Z184⟩,⟨Z1044,Z4805,Z1044,Z1044⟩,⟨Z1588,(R Z5432 u93 93),Z1588,Z1588⟩,⟨(R u49 Z2527 49),Z6648,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3583,(R Z7535 u118 118),Z340⟩,⟨Z1167,Z5034,Z1167,Z1167⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨(R u113 Z2720 113),(R Z6869 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3817,(R (R Z7673 u40 40) u88 88),(R u43 Z531 43)⟩,⟨Z1313,(R (R Z5120 u14 14) u78 78),Z1313,Z1313⟩,⟨(R (R Z2018 u40 40) u47 47),(R Z6124 u88 88),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R Z6995 u40 40) u92 92),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3171 64),(R (R Z7228 u88 88) u92 92),(R u1 Z39 1)⟩,⟨Z956,Z4448,Z956,Z956⟩,⟨Z1473,Z5271,Z1473,Z1473⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z6460 u88 88),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩⟩,⟨⟨(R u65 Z221 65),Z3415,(R Z7440 u118 118),(R u65 Z221 65)⟩,⟨(R (R Z1094 u81 81) u93 93),Z4879,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R Z1619 u93 93),Z5484,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2588 49),Z6739,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3637,(R Z7584 u118 118),(R u16 Z361 16)⟩,⟨(R Z1198 u88 88),(R (R Z5067 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1859 u40 40) u44 44),Z5847,(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨Z2797,(R Z6905 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z589 u44 44),Z3873,(R Z7701 u118 118),(R Z589 u44 44)⟩,⟨Z1330,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1330,Z1330⟩,⟨Z2081,(R Z6196 u92 92),Z2081,Z2081⟩,⟨Z2968,Z7042,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3252,(R Z7250 u92 92),(R u65 Z71 65)⟩,⟨(R Z988 u81 81),(R (R Z4733 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1530,Z5334,Z1530,Z1530⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3498,Z7459,(R Z272 u14 14)⟩,⟨Z1110,(R (R Z4917 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1636,(R Z5532 u93 93),Z1636,Z1636⟩,⟨Z2650,Z6797,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z414 1),Z3688,(R Z7614 u118 118),(R u1 Z414 1)⟩,⟨Z1219,(R (R Z5086 u14 14) u78 78),Z1219,Z1219⟩,⟨Z1886,Z5996,Z1886,Z1886⟩,⟨Z2821,Z6943,Z2821,Z2821⟩⟩,⟨⟨Z724,Z4064,(R (R Z7744 u92 92) u118 118),Z724⟩,⟨Z1362,(R (R Z5163 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6316,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2990,(R Z7091 u118 118),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z160,(R u64 (R u48 Z3280 48) 64),(R Z7401 u92 92),Z160⟩,⟨Z1004,(R (R Z4767 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1572,Z5402,Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6584,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3548,(R Z7507 u88 88),Z308⟩,⟨Z1149,Z4963,Z1149,Z1149⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5596,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2671,(R Z6839 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R Z485 u14 14),Z3756,(R (R Z7647 u88 88) u92 92),(R Z485 u14 14)⟩,⟨Z1278,(R (R Z5103 u14 14) u78 78),Z1278,Z1278⟩,⟨(R (R Z1965 u40 40) u46 46),Z6060,(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2841,Z6964,Z2841,Z2841⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (R Z4164 u14 14) u78 78),(R Z7778 u118 118),(R u48 (R u16 Z795 16) 48)⟩,⟨(R Z1409 u92 92),(R (R Z5187 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2206,Z6368,Z2206,Z2206⟩,⟨(R u107 Z3035 107),Z7137,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3104 u92 92) u128 128),Z7200,(R u65 Z23 65)⟩,⟨Z924,Z4316,Z924,Z924⟩,⟨Z1432,(R Z5224 u93 93),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R Z6428 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z188,Z3359,(R Z7426 u88 88),Z188⟩,⟨Z1063,Z4822,Z1063,Z1063⟩,⟨Z1592,Z5436,Z1592,Z1592⟩,⟨(R u49 Z2531 49),(R Z6676 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z3593,(R Z7555 u40 40),Z347⟩,⟨Z1186,Z5053,Z1186,Z1186⟩,⟨Z1782,(R Z5711 u93 93),Z1782,Z1782⟩,⟨Z2748,Z6884,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z548 107),Z3825,(R (R Z7678 u88 88) u118 118),(R u107 Z548 107)⟩,⟨Z1317,(R (R Z5125 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2032,Z6136,Z2032,Z2032⟩,⟨(R u113 Z2921 113),Z7002,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3191,(R (R Z7232 u40 40) u88 88),(R u1 Z43 1)⟩,⟨Z960,(R Z4540 u93 93),Z960,Z960⟩,⟨Z1487,Z5297,Z1487,Z1487⟩,⟨(R u109 Z2316 109),(R Z6468 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3462,(R Z7445 u92 92),(R u65 Z231 65)⟩,⟨Z1098,(R (R Z4904 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1623,Z5509,Z1623,Z1623⟩,⟨(R u113 Z2603 113),(R Z6754 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3653,(R Z7589 u92 92),(R u16 Z370 16)⟩,⟨Z1204,(R (R Z5072 u14 14) u78 78),Z1204,Z1204⟩,⟨Z1869,Z5871,Z1869,Z1869⟩,⟨Z2807,Z6909,Z2807,Z2807⟩⟩,⟨⟨(R Z613 u80 80),Z3881,(R Z7721 u40 40),(R Z613 u80 80)⟩,⟨Z1340,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1340,Z1340⟩,⟨Z2088,(R Z6220 u118 118),Z2088,Z2088⟩,⟨Z2973,Z7069,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3261 u128 128),Z7258,(R u1 Z91 1)⟩,⟨Z992,(R (R Z4752 u14 14) u78 78),Z992,Z992⟩,⟨(R Z1540 u14 14),Z5348,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6538 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z283,Z3505,(R Z7477 u40 40),Z283⟩,⟨Z1114,Z4922,Z1114,Z1114⟩,⟨(R u64 (R u16 Z1641 16) 64),Z5549,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2654,(R Z6808 u92 92),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z437 65),Z3712,(R Z7628 u118 118),(R u65 Z437 65)⟩,⟨Z1223,(R (R Z5090 u14 14) u78 78),Z1223,Z1223⟩,⟨(R u45 Z1892 45),Z6012,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2828,(R Z6949 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z764,(R (R Z4124 u14 14) u78 78),(R (R Z7754 u40 40) u92 92),Z764⟩,⟨Z1375,(R (R Z5169 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2175,(R Z6328 u40 40),Z2175,Z2175⟩,⟨Z2995,(R Z7107 u88 88),Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z165,(R u64 (R u48 Z3284 48) 64),(R Z7405 u40 40),Z165⟩,⟨Z1008,Z4781,Z1008,Z1008⟩,⟨Z1576,Z5414,Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z319,Z3557,(R Z7512 u92 92),Z319⟩,⟨Z1153,Z4979,Z1153,Z1153⟩,⟨Z1731,Z5613,Z1731,Z1731⟩,⟨Z2675,(R (R Z6844 u92 92) u118 118),Z2675,Z2675⟩⟩,⟨⟨Z499,Z3773,(R Z7652 u88 88),Z499⟩,⟨Z1290,(R (R Z5107 u14 14) u78 78),Z1290,Z1290⟩,⟨Z1982,Z6070,Z1982,Z1982⟩,⟨Z2847,(R (R Z6972 u88 88) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4177 u14 14) u78 78),(R Z7787 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1415,(R (R Z5191 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u43 Z2224 43),Z6384,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),(R Z7141 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3065 64),(R Z7167 u118 118),(R u1 Z4 1)⟩,⟨Z894,(R (R Z4187 u14 14) u78 78),(R Z7808 u118 118),Z894⟩,⟨Z1420,Z5198,Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R Z6404 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z175,Z3324,(R Z7411 u88 88),Z175⟩,⟨Z1031,Z4791,Z1031,Z1031⟩,⟨Z1581,Z5419,Z1581,Z1581⟩,⟨(R u113 Z2518 113),(R Z6616 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z330,Z3570,(R (R Z7525 u40 40) u92 92),Z330⟩,⟨Z1158,Z4992,Z1158,Z1158⟩,⟨Z1755,(R Z5653 u93 93),Z1755,Z1755⟩,⟨Z2680,Z6851,Z2680,Z2680⟩⟩,⟨⟨(R Z507 u78 78),Z3799,(R Z7657 u88 88),(R Z507 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5113 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z1992 u118 118),Z6092,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R u64 Z2858 64),(R Z6979 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3134 109),(R Z7215 u88 88),(R u65 Z30 65)⟩,⟨(R Z931 u81 81),Z4356,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1439,Z5248,Z1439,Z1439⟩,⟨(R u107 Z2277 107),Z6440,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z193,Z3378,(R Z7432 u88 88),Z193⟩,⟨Z1072,Z4830,Z1072,Z1072⟩,⟨Z1606,Z5448,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z352,Z3602,(R Z7570 u88 88),Z352⟩,⟨Z1191,(R (R Z5060 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u107 Z1827 107),Z5783,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2756,(R Z6891 u92 92),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z558 107),Z3845,(R Z7685 u88 88),(R u107 Z558 107)⟩,⟨Z1322,(R (R Z5130 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2044,(R Z6156 u118 118),Z2044,Z2044⟩,⟨Z2946,(R Z7012 u118 118),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3208 u118 118) u128 128),(R Z7238 u92 92),(R u65 Z64 65)⟩,⟨Z971,Z4636,Z971,Z971⟩,⟨Z1519,Z5321,Z1519,Z1519⟩,⟨(R u109 Z2321 109),(R Z6486 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3472,(R Z7451 u92 92),Z244⟩,⟨Z1103,(R (R Z4909 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u16 Z1628 16),Z5517,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2614 113),(R Z6781 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3672,(R Z7595 u92 92),(R (R Z400 u80 80) u88 88)⟩,⟨Z1210,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1210,Z1210⟩,⟨Z1877,Z5972,Z1877,Z1877⟩,⟨Z2812,Z6933,Z2812,Z2812⟩⟩,⟨⟨Z618,(R (R Z3980 u14 14) u78 78),(R Z7733 u92 92),Z618⟩,⟨Z1351,(R (R Z5151 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2098,(R Z6302 u88 88),Z2098,Z2098⟩,⟨Z2983,Z7074,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3268 64),(R Z7283 u118 118),(R u65 Z118 65)⟩,⟨Z997,(R (R (R Z4757 u14 14) u78 78) u93 93),Z997,Z997⟩,⟨Z1560,(R Z5372 u93 93),Z1560,Z1560⟩,⟨(R u49 Z2491 49),(R (R Z6556 u92 92) u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3522,Z7492,(R Z294 u78 78)⟩,⟨Z1138,Z4950,Z1138,Z1138⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5574,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2664,(R Z6820 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z459,Z3719,(R Z7638 u88 88),Z459⟩,⟨Z1254,(R (R Z5095 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u109 Z1925 109),Z6036,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2834,Z6956,Z2834,Z2834⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4144 u14 14) u78 78),(R Z7761 u92 92),(R Z775 u80 80)⟩,⟨Z1397,(R (R Z5175 u14 14) u78 78),Z1397,Z1397⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨(R u43 Z3009 43),(R Z7116 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3080,Z7191,(R u1 Z9 1)⟩,⟨Z906,Z4208,(R Z7828 u118 118),Z906⟩,⟨Z1424,Z5210,Z1424,Z1424⟩,⟨(R u107 Z2234 107),(R Z6412 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z180,Z3337,Z7415,Z180⟩,⟨(R (R Z1040 u88 88) u92 92),Z4800,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1585,Z5427,Z1585,Z1585⟩,⟨(R u49 Z2524 49),Z6636,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z334,Z3578,Z7532,Z334⟩,⟨Z1162,Z5018,Z1162,Z1162⟩,⟨Z1772,Z5666,Z1772,Z1772⟩,⟨(R u49 Z2694 49),(R Z6857 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3813,(R Z7664 u88 88),(R Z511 u78 78)⟩,⟨Z1310,(R (R Z5117 u14 14) u78 78),Z1310,Z1310⟩,⟨Z1996,Z6116,Z1996,Z1996⟩,⟨(R (R Z2889 u88 88) u118 118),Z6989,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3145 109),(R Z7223 u118 118),(R u1 Z36 1)⟩,⟨Z936,Z4408,Z936,Z936⟩,⟨Z1470,(R Z5258 u93 93),Z1470,Z1470⟩,⟨(R u45 Z2308 45),(R (R Z6454 u88 88) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3386,Z7437,(R u1 Z200 1)⟩,⟨(R (R Z1090 u81 81) u93 93),Z4865,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1616,Z5469,Z1616,Z1616⟩,⟨(R u49 Z2576 49),(R Z6725 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,Z3632,(R Z7576 u88 88),Z356⟩,⟨(R Z1195 u88 88),(R (R Z5064 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1841,Z5787,Z1841,Z1841⟩,⟨Z2787,Z6902,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z577 16),Z3861,(R (R Z7691 u40 40) u92 92),(R u16 Z577 16)⟩,⟨Z1327,(R (R Z5135 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2076,Z6184,Z2076,Z2076⟩,⟨Z2962,(R Z7032 u118 118),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3220 64),Z7246,(R u65 Z68 65)⟩,⟨(R Z984 u81 81),Z4720,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1524,Z5328,Z1524,Z1524⟩,⟨(R u109 Z2325 109),Z6501,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3493,Z7456,(R Z268 u14 14)⟩,⟨Z1107,(R (R Z4913 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u16 Z1633 16),Z5526,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2645,Z6788,Z2645,Z2645⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3683,Z7602,(R (R Z404 u80 80) u88 88)⟩,⟨Z1215,(R (R Z5082 u14 14) u78 78),Z1215,Z1215⟩,⟨Z1883,(R Z5984 u88 88),Z1883,Z1883⟩,⟨Z2818,Z6937,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z657 109),Z4036,(R (R Z7737 u92 92) u118 118),(R u109 Z657 109)⟩,⟨(R Z1359 u92 92),(R (R Z5156 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2102,(R Z6310 u92 92),Z2102,Z2102⟩,⟨Z2987,(R Z7083 u88 88),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R u48 Z3274 48) 64),Z7398,(R u65 Z130 65)⟩,⟨Z1001,(R (R Z4764 u14 14) u78 78),Z1001,Z1001⟩,⟨(R (R Z1568 u78 78) u93 93),Z5380,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2497 49),Z6572,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3545,(R Z7503 u88 88),(R Z298 u78 78)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4957,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),Z5586,(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2668,Z6830,Z2668,Z2668⟩⟩,⟨⟨(R Z480 u14 14),Z3735,(R (R Z7643 u88 88) u92 92),(R Z480 u14 14)⟩,⟨Z1267,(R (R Z5100 u14 14) u78 78),Z1267,Z1267⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨Z2838,(R Z6961 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (R Z4152 u14 14) u78 78),(R Z7772 u118 118),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1404,(R (R Z5180 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2203,(R Z6356 u88 88),Z2203,Z2203⟩,⟨(R u107 Z3028 107),Z7126,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3101 u92 92) u128 128),(R Z7196 u40 40),(R u65 Z19 65)⟩,⟨Z921,Z4276,(R (R Z7838 u40 40) u118 118),Z921⟩,⟨Z1428,Z5219,Z1428,Z1428⟩,⟨(R u107 Z2238 107),Z6422,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z185,Z3353,(R Z7423 u88 88),Z185⟩,⟨Z1051,Z4809,Z1051,Z1051⟩,⟨Z1589,Z5433,Z1589,Z1589⟩,⟨(R u49 Z2528 49),(R Z6656 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z341,Z3585,Z7536,Z341⟩,⟨Z1168,Z5044,Z1168,Z1168⟩,⟨Z1779,Z5692,Z1779,Z1779⟩,⟨(R u113 Z2725 113),(R (R Z6870 u40 40) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3818,(R (R (R Z7674 u40 40) u88 88) u118 118),(R u107 Z542 107)⟩,⟨Z1314,(R (R Z5121 u14 14) u78 78),Z1314,Z1314⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z6130 u92 92),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2893,(R (R Z6997 u92 92) u118 118),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3173 64),(R Z7229 u88 88),(R u1 Z40 1)⟩,⟨Z957,Z4456,Z957,Z957⟩,⟨Z1474,Z5274,Z1474,Z1474⟩,⟨(R u109 Z2313 109),(R Z6462 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3417,Z7441,(R u65 Z225 65)⟩,⟨Z1095,Z4898,Z1095,Z1095⟩,⟨(R Z1620 u93 93),Z5488,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2590 49),Z6740,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3639,Z7585,(R u16 Z364 16)⟩,⟨(R Z1199 u88 88),(R (R Z5069 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1862 u40 40) u44 44),Z5857,(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨Z2803,Z6906,Z2803,Z2803⟩⟩,⟨⟨Z593,Z3875,Z7703,Z593⟩,⟨Z1333,(R (R (R Z5142 u14 14) u78 78) u93 93),Z1333,Z1333⟩,⟨Z2082,Z6204,Z2082,Z2082⟩,⟨Z2970,(R Z7043 u92 92),Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z87,Z3255,(R (R Z7251 u40 40) u92 92),Z87⟩,⟨Z989,Z4747,Z989,Z989⟩,⟨Z1532,Z5337,Z1532,Z1532⟩,⟨(R u109 Z2360 109),(R Z6520 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3500,(R Z7464 u118 118),(R Z273 u14 14)⟩,⟨Z1111,(R (R Z4918 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u16 Z1637 16),(R Z5536 u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2651,(R Z6800 u40 40),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z420 1),Z3707,(R (R Z7619 u40 40) u118 118),(R u1 Z420 1)⟩,⟨Z1220,(R (R Z5087 u14 14) u78 78),Z1220,Z1220⟩,⟨Z1887,Z6000,Z1887,Z1887⟩,⟨Z2822,Z6944,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z732 16),Z4072,(R Z7745 u92 92),(R u16 Z732 16)⟩,⟨Z1364,(R (R Z5164 u14 14) u78 78),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6318,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2991,Z7092,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z161,(R u64 (R u48 Z3281 48) 64),Z7402,Z161⟩,⟨Z1005,Z4768,Z1005,Z1005⟩,⟨Z1573,Z5405,Z1573,Z1573⟩,⟨(R u113 Z2507 113),(R Z6586 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3551,(R (R Z7508 u88 88) u118 118),Z309⟩,⟨Z1150,Z4964,Z1150,Z1150⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5597,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2672,(R Z6840 u92 92),Z2672,Z2672⟩⟩,⟨⟨Z488,Z3763,(R (R (R Z7648 u88 88) u92 92) u118 118),Z488⟩,⟨Z1279,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1279,Z1279⟩,⟨(R (R Z1967 u40 40) u46 46),(R Z6062 u92 92),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨(R u64 Z2842 64),(R Z6967 u118 118),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (R Z4168 u14 14) u78 78),Z7779,(R u48 (R u16 Z796 16) 48)⟩,⟨(R Z1410 u92 92),(R (R Z5188 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2217 43),Z6372,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3037 107),Z7138,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,(R Z7203 u88 88),(R u65 Z24 65)⟩,⟨Z926,Z4319,Z926,Z926⟩,⟨Z1433,Z5225,Z1433,Z1433⟩,⟨(R u107 Z2270 107),Z6430,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z189,Z3372,(R (R Z7428 u40 40) u88 88),Z189⟩,⟨Z1064,Z4823,Z1064,Z1064⟩,⟨Z1593,Z5437,Z1593,Z1593⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z348,Z3595,(R Z7561 u118 118),Z348⟩,⟨Z1187,Z5055,Z1187,Z1187⟩,⟨Z1784,(R Z5714 u93 93),Z1784,Z1784⟩,⟨Z2749,Z6886,Z2749,Z2749⟩⟩,⟨⟨(R u107 Z551 107),Z3830,(R Z7679 u88 88),(R u107 Z551 107)⟩,⟨Z1318,(R (R Z5126 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2034,Z6140,Z2034,Z2034⟩,⟨(R u113 Z2928 113),(R Z7003 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3203,(R Z7233 u88 88),(R u1 Z44 1)⟩,⟨Z962,Z4576,Z962,Z962⟩,⟨Z1488,Z5307,Z1488,Z1488⟩,⟨(R u109 Z2317 109),(R (R Z6472 u40 40) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3463,(R (R Z7447 u40 40) u92 92),(R u65 Z232 65)⟩,⟨Z1099,(R (R Z4905 u14 14) u78 78),Z1099,Z1099⟩,⟨(R Z1624 u93 93),(R Z5510 u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2604 113),Z6755,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z3654,(R Z7590 u92 92),Z380⟩,⟨Z1205,(R (R Z5073 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1870,Z5872,Z1870,Z1870⟩,⟨Z2808,(R Z6913 u118 118),Z2808,Z2808⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3882,(R Z7723 u118 118),(R (R Z614 u80 80) u92 92)⟩,⟨Z1341,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1341,Z1341⟩,⟨Z2091,Z6294,Z2091,Z2091⟩,⟨Z2975,(R Z7070 u88 88),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3262 u128 128),(R Z7261 u118 118),(R u1 Z100 1)⟩,⟨Z993,(R (R Z4753 u14 14) u78 78),Z993,Z993⟩,⟨Z1541,Z5349,Z1541,Z1541⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6540 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z285,Z3506,(R Z7483 u118 118),Z285⟩,⟨Z1115,Z4942,Z1115,Z1115⟩,⟨(R u16 Z1642 16),Z5550,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2659,Z6809,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z440 65),Z3713,(R (R Z7633 u88 88) u92 92),(R u65 Z440 65)⟩,⟨Z1224,(R (R (R Z5091 u14 14) u78 78) u93 93),Z1224,Z1224⟩,⟨(R u45 Z1904 45),(R Z6016 u118 118),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2829,Z6950,Z2829,Z2829⟩⟩,⟨⟨Z767,(R (R Z4128 u14 14) u78 78),(R (R (R Z7755 u40 40) u92 92) u118 118),Z767⟩,⟨Z1381,(R (R Z5170 u14 14) u78 78),Z1381,Z1381⟩,⟨(R (R Z2176 u44 44) u46 46),Z6332,(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨Z2996,(R (R Z7108 u88 88) u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z166,Z3318,Z7406,Z166⟩,⟨Z1009,Z4783,Z1009,Z1009⟩,⟨Z1577,Z5415,Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z6604,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3563,Z7519,Z320⟩,⟨Z1154,Z4981,Z1154,Z1154⟩,⟨Z1742,Z5614,Z1742,Z1742⟩,⟨Z2676,(R Z6846 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z500,Z3793,(R Z7653 u88 88),Z500⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5108 u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z1984,Z6072,Z1984,Z1984⟩,⟨(R u64 Z2849 64),(R Z6973 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4179 u14 14) u78 78),Z7788,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1416,(R (R Z5192 u14 14) u78 78),Z1416,Z1416⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R Z6388 u118 118),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u107 Z3045 107),Z7142,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3067,Z7188,(R u1 Z5 1)⟩,⟨Z900,(R (R Z4188 u14 14) u78 78),Z7809,Z900⟩,⟨Z1421,Z5207,Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z176,Z3325,Z7412,Z176⟩,⟨(R (R Z1036 u88 88) u92 92),Z4796,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1582,(R Z5420 u93 93),Z1582,Z1582⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6620,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z331,Z3572,(R Z7526 u92 92),Z331⟩,⟨Z1159,Z4994,Z1159,Z1159⟩,⟨Z1756,(R Z5660 u93 93),Z1756,Z1756⟩,⟨Z2681,(R Z6852 u118 118),Z2681,Z2681⟩⟩,⟨⟨(R Z508 u78 78),Z3800,(R Z7658 u88 88),(R Z508 u78 78)⟩,⟨Z1307,(R (R Z5114 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z1993 u118 118),Z6094,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2872,(R Z6980 u88 88),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3137 109),Z7216,(R u65 Z32 65)⟩,⟨(R Z932 u81 81),Z4364,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1467,Z5251,Z1467,Z1467⟩,⟨(R u107 Z2278 107),Z6442,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z194,Z3380,(R Z7434 u92 92),Z194⟩,⟨Z1078,Z4834,Z1078,Z1078⟩,⟨Z1607,Z5450,Z1607,Z1607⟩,⟨(R u113 Z2557 113),Z6713,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3610,(R Z7571 u88 88),Z353⟩,⟨Z1192,(R (R Z5061 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u107 Z1828 107),Z5784,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2757,Z6892,Z2757,Z2757⟩⟩,⟨⟨Z559,Z3847,(R Z7688 u92 92),Z559⟩,⟨Z1323,(R (R Z5131 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2046,Z6160,Z2046,Z2046⟩,⟨Z2956,Z7013,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3209 u118 118),Z7240,(R u65 Z65 65)⟩,⟨Z979,Z4644,Z979,Z979⟩,⟨Z1520,Z5323,Z1520,Z1520⟩,⟨(R u109 Z2322 109),(R Z6488 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3488,Z7453,Z247⟩,⟨Z1104,(R (R (R Z4910 u14 14) u78 78) u93 93),Z1104,Z1104⟩,⟨Z1630,Z5519,Z1630,Z1630⟩,⟨(R u113 Z2616 113),Z6782,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3677,Z7598,(R Z401 u80 80)⟩,⟨Z1212,(R (R Z5078 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨Z2815,(R Z6934 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u45 Z634 45),Z3997,(R Z7734 u92 92),(R u45 Z634 45)⟩,⟨Z1352,(R (R Z5153 u14 14) u78 78),Z1352,Z1352⟩,⟨(R Z2099 u112 112),(R Z6304 u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2984,Z7077,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u48 Z3270 48) 64),Z7284,(R u65 Z126 65)⟩,⟨Z998,(R (R Z4758 u14 14) u78 78),Z998,Z998⟩,⟨Z1563,Z5374,Z1563,Z1563⟩,⟨(R u49 Z2492 49),(R Z6560 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3524,Z7493,(R Z295 u78 78)⟩,⟨(R Z1142 u88 88),Z4952,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5576,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2665,(R Z6821 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z463,Z3721,(R (R Z7639 u88 88) u118 118),Z463⟩,⟨Z1255,(R (R Z5096 u14 14) u78 78),Z1255,Z1255⟩,⟨(R u109 Z1930 109),Z6042,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2835,Z6957,Z2835,Z2835⟩⟩,⟨⟨Z776,(R (R (R Z4148 u14 14) u78 78) u93 93),(R (R Z7763 u92 92) u118 118),Z776⟩,⟨Z1399,(R (R Z5176 u14 14) u78 78),Z1399,Z1399⟩,⟨Z2200,Z6344,Z2200,Z2200⟩,⟨(R u43 Z3015 43),(R Z7118 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3092,(R Z7192 u92 92),(R u1 Z12 1)⟩,⟨Z907,Z4216,(R (R Z7833 u40 40) u118 118),Z907⟩,⟨Z1425,(R Z5211 u93 93),Z1425,Z1425⟩,⟨(R u107 Z2235 107),Z6414,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z181,Z3349,(R Z7417 u40 40),Z181⟩,⟨(R (R Z1041 u88 88) u92 92),Z4801,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1586,Z5428,Z1586,Z1586⟩,⟨(R u49 Z2525 49),(R Z6640 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,Z3581,(R Z7533 u40 40),Z335⟩,⟨Z1164,Z5020,Z1164,Z1164⟩,⟨Z1773,Z5668,Z1773,Z1773⟩,⟨(R u113 Z2718 113),Z6860,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z3814,(R Z7668 u88 88),Z512⟩,⟨Z1311,(R (R Z5118 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2012,Z6118,Z2012,Z2012⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),Z6990,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3158,Z7225,(R u1 Z37 1)⟩,⟨Z941,Z4416,Z941,Z941⟩,⟨Z1471,(R Z5265 u93 93),Z1471,Z1471⟩,⟨(R u45 Z2309 45),(R (R Z6456 u88 88) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3412,(R Z7438 u40 40),(R u1 Z201 1)⟩,⟨(R Z1091 u81 81),Z4866,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1617,Z5475,Z1617,Z1617⟩,⟨(R u49 Z2579 49),Z6735,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3633,(R Z7578 u92 92),(R u16 Z358 16)⟩,⟨(R Z1196 u88 88),(R (R Z5065 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1853,Z5788,Z1853,Z1853⟩,⟨Z2795,Z6903,Z2795,Z2795⟩⟩,⟨⟨Z579,Z3866,(R (R Z7693 u92 92) u118 118),Z579⟩,⟨Z1328,(R (R Z5136 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2078,(R Z6186 u88 88),Z2078,Z2078⟩,⟨Z2965,Z7038,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3229,(R Z7248 u92 92),(R u65 Z69 65)⟩,⟨(R Z985 u81 81),Z4724,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1526,(R Z5329 u93 93),Z1526,Z1526⟩,⟨(R u109 Z2326 109),Z6502,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3495,(R Z7457 u118 118),(R Z269 u14 14)⟩,⟨Z1108,(R (R Z4914 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u64 Z1634 64),Z5529,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2646,(R Z6794 u88 88),Z2646,Z2646⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3684,Z7605,(R (R Z405 u80 80) u88 88)⟩,⟨Z1216,(R (R Z5084 u14 14) u78 78),Z1216,Z1216⟩,⟨Z1884,(R Z5992 u92 92),Z1884,Z1884⟩,⟨Z2819,Z6938,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4052 u14 14) u78 78),(R Z7738 u92 92),(R u109 Z659 109)⟩,⟨Z1360,(R (R Z5161 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6312 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2988,(R Z7085 u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u48 Z3276 48) 64),(R Z7399 u88 88),Z141⟩,⟨Z1002,(R (R Z4765 u14 14) u78 78),Z1002,Z1002⟩,⟨(R (R Z1569 u78 78) u93 93),Z5381,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2499 49),(R Z6578 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3546,(R Z7505 u88 88),(R Z299 u78 78)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4959,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),Z5588,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2669,(R Z6833 u40 40),Z2669,Z2669⟩⟩,⟨⟨Z483,Z3737,(R (R Z7644 u88 88) u92 92),Z483⟩,⟨Z1275,(R (R Z5101 u14 14) u78 78),Z1275,Z1275⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨Z2839,Z6962,Z2839,Z2839⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (R Z4156 u14 14) u78 78),Z7773,(R u48 (R u16 Z787 16) 48)⟩,⟨(R Z1407 u92 92),(R (R Z5181 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2204,(R Z6362 u92 92),Z2204,Z2204⟩,⟨(R u107 Z3031 107),(R Z7128 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3102 u92 92),(R Z7198 u118 118),(R u65 Z20 65)⟩,⟨Z922,Z4300,(R Z7843 u118 118),Z922⟩,⟨Z1429,Z5222,Z1429,Z1429⟩,⟨(R u107 Z2239 107),Z6424,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z186,Z3355,(R (R Z7424 u88 88) u92 92),Z186⟩,⟨Z1057,Z4813,Z1057,Z1057⟩,⟨Z1590,Z5434,Z1590,Z1590⟩,⟨(R u49 Z2529 49),(R (R Z6660 u40 40) u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z3589,(R Z7542 u118 118),Z343⟩,⟨Z1174,Z5051,Z1174,Z1174⟩,⟨Z1780,Z5702,Z1780,Z1780⟩,⟨(R u113 Z2726 113),(R Z6871 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3821,(R (R Z7675 u40 40) u88 88),(R u107 Z545 107)⟩,⟨Z1315,(R (R Z5123 u14 14) u78 78),Z1315,Z1315⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z6132 u92 92),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R u49 Z2902 49),(R Z6998 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3176,(R Z7230 u88 88),(R u1 Z41 1)⟩,⟨Z958,Z4460,Z958,Z958⟩,⟨Z1475,Z5276,Z1475,Z1475⟩,⟨(R u109 Z2314 109),(R Z6464 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3433,Z7442,(R u65 Z226 65)⟩,⟨Z1096,Z4899,Z1096,Z1096⟩,⟨(R Z1621 u93 93),Z5495,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2591 49),(R Z6742 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z365,Z3641,Z7586,Z365⟩,⟨Z1202,(R (R Z5070 u14 14) u78 78),Z1202,Z1202⟩,⟨(R (R Z1863 u40 40) u44 44),Z5869,(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨Z2804,(R Z6907 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z606,Z3876,Z7709,Z606⟩,⟨Z1338,(R (R (R Z5144 u14 14) u78 78) u93 93),Z1338,Z1338⟩,⟨Z2085,Z6208,Z2085,Z2085⟩,⟨Z2971,Z7048,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z88,(R Z3258 u128 128),(R (R Z7253 u92 92) u118 118),Z88⟩,⟨Z990,Z4750,Z990,Z990⟩,⟨Z1534,Z5339,Z1534,Z1534⟩,⟨(R u109 Z2361 109),Z6526,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z276,Z3501,Z7465,Z276⟩,⟨Z1112,(R (R Z4919 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u16 Z1639 16),(R Z5539 u93 93),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2652,Z6801,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z423 1),Z3708,(R Z7621 u40 40),(R u1 Z423 1)⟩,⟨Z1221,(R (R Z5088 u14 14) u78 78),Z1221,Z1221⟩,⟨Z1888,(R Z6006 u40 40),Z1888,Z1888⟩,⟨Z2823,(R Z6947 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R Z750 u47 47),Z4076,(R Z7746 u92 92),(R Z750 u47 47)⟩,⟨Z1365,(R (R Z5166 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6320,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2993,(R Z7095 u88 88),Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z162,(R u64 Z3282 64),Z7403,Z162⟩,⟨Z1006,Z4771,Z1006,Z1006⟩,⟨Z1574,Z5412,Z1574,Z1574⟩,⟨(R u113 Z2508 113),(R Z6588 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z3553,(R Z7509 u88 88),Z310⟩,⟨Z1151,Z4967,Z1151,Z1151⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5600 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2673,(R (R Z6842 u40 40) u92 92),Z2673,Z2673⟩⟩,⟨⟨Z489,Z3765,(R (R Z7649 u88 88) u92 92),Z489⟩,⟨Z1283,(R (R Z5105 u14 14) u78 78),Z1283,Z1283⟩,⟨Z1973,(R Z6064 u92 92),Z1973,Z1973⟩,⟨Z2844,Z6969,Z2844,Z2844⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R (R Z4173 u14 14) u78 78),(R (R Z7783 u40 40) u118 118),(R u48 (R u16 Z797 16) 48)⟩,⟨(R Z1411 u92 92),(R (R Z5189 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2222 43),Z6376,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R Z7139 u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3108 45),(R Z7205 u92 92),(R u65 Z25 65)⟩,⟨Z927,Z4336,Z927,Z927⟩,⟨Z1434,Z5231,Z1434,Z1434⟩,⟨(R u107 Z2271 107),(R Z6434 u118 118),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z190,Z3373,(R Z7429 u88 88),Z190⟩,⟨Z1065,Z4825,Z1065,Z1065⟩,⟨Z1603,Z5439,Z1603,Z1603⟩,⟨(R u113 Z2550 113),(R Z6692 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z349,Z3598,(R Z7567 u88 88),Z349⟩,⟨Z1188,(R (R Z5057 u14 14) u78 78),Z1188,Z1188⟩,⟨(R u43 Z1789 43),(R Z5716 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2750,Z6887,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z554 107),Z3837,(R Z7680 u88 88),(R u107 Z554 107)⟩,⟨Z1319,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1319,Z1319⟩,⟨Z2038,Z6144,Z2038,Z2038⟩,⟨(R u113 Z2934 113),Z7004,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3205 u118 118) u128 128),(R (R Z7234 u88 88) u118 118),(R u1 Z45 1)⟩,⟨Z967,Z4580,Z967,Z967⟩,⟨Z1489,Z5308,Z1489,Z1489⟩,⟨(R u109 Z2318 109),(R Z6476 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3464,(R Z7448 u92 92),(R u65 Z233 65)⟩,⟨Z1100,(R (R Z4906 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1625,Z5511,Z1625,Z1625⟩,⟨(R u113 Z2605 113),(R Z6758 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,Z3656,(R (R Z7591 u40 40) u92 92),Z383⟩,⟨Z1206,(R (R Z5074 u14 14) u78 78),Z1206,Z1206⟩,⟨Z1873,(R Z5906 u88 88),Z1873,Z1873⟩,⟨Z2809,Z6914,Z2809,Z2809⟩⟩,⟨⟨(R Z615 u92 92),Z3883,Z7724,(R Z615 u92 92)⟩,⟨Z1342,(R (R Z5148 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2094,Z6296,Z2094,Z2094⟩,⟨Z2976,Z7071,Z2976,Z2976⟩⟩⟩,⟨⟨⟨Z113,Z3263,(R Z7268 u118 118),Z113⟩,⟨Z994,(R (R Z4754 u14 14) u78 78),Z994,Z994⟩,⟨(R Z1545 u14 14),(R Z5352 u93 93),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6550 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z286,Z3517,(R Z7484 u118 118),Z286⟩,⟨Z1126,Z4944,Z1126,Z1126⟩,⟨(R u64 Z1643 64),Z5555,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2661,Z6810,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z446 65),Z3715,(R Z7634 u88 88),(R u65 Z446 65)⟩,⟨Z1225,(R (R Z5092 u14 14) u78 78),Z1225,Z1225⟩,⟨(R u45 Z1905 45),Z6020,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2830,Z6951,Z2830,Z2830⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4132 u14 14) u78 78),(R (R Z7757 u40 40) u92 92),(R Z772 u80 80)⟩,⟨Z1382,(R (R Z5171 u14 14) u78 78),Z1382,Z1382⟩,⟨(R (R Z2177 u44 44) u46 46),(R Z6334 u118 118),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨Z2997,(R Z7109 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z167,Z3320,(R Z7407 u118 118),Z167⟩,⟨Z1018,Z4787,Z1018,Z1018⟩,⟨Z1578,Z5416,Z1578,Z1578⟩,⟨(R u113 Z2513 113),(R Z6608 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z321,Z3564,(R Z7522 u92 92),Z321⟩,⟨Z1155,Z4982,Z1155,Z1155⟩,⟨Z1743,Z5623,Z1743,Z1743⟩,⟨Z2677,Z6848,Z2677,Z2677⟩⟩,⟨⟨Z501,Z3794,(R (R Z7654 u40 40) u88 88),Z501⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5109 u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z1987,Z6076,Z1987,Z1987⟩,⟨(R u64 Z2851 64),(R Z6974 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4180 u14 14) u78 78),(R Z7791 u118 118),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1417,Z5194,Z1417,Z1417⟩,⟨(R u107 Z2226 107),Z6392,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,Z7143,Z3047,Z3047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3070 64),Z7189,(R u1 Z6 1)⟩,⟨Z904,Z4196,(R Z7812 u118 118),Z904⟩,⟨Z1422,Z5208,Z1422,Z1422⟩,⟨(R u107 Z2232 107),(R Z6409 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z178,Z3326,(R Z7413 u92 92),Z178⟩,⟨(R (R Z1037 u88 88) u92 92),Z4798,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1583,Z5421,Z1583,Z1583⟩,⟨Z2522,Z6624,Z2522,Z2522⟩⟩,⟨⟨Z332,Z3574,(R (R Z7527 u92 92) u118 118),Z332⟩,⟨Z1160,Z4999,Z1160,Z1160⟩,⟨Z1768,(R Z5662 u93 93),Z1768,Z1768⟩,⟨(R u49 Z2682 49),Z6853,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z509,Z3810,(R Z7662 u88 88),Z509⟩,⟨Z1308,(R (R Z5115 u14 14) u78 78),Z1308,Z1308⟩,⟨(R Z1994 u118 118),Z6096,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6982 u92 92),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u109 Z3139 109),(R Z7217 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z933 u81 81),(R Z4380 u93 93),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1468,Z5255,Z1468,Z1468⟩,⟨(R Z2294 u112 112),Z6444,(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,Z7435,(R u1 Z195 1)⟩,⟨Z1084,Z4860,Z1084,Z1084⟩,⟨Z1608,(R Z5458 u93 93),Z1608,Z1608⟩,⟨(R u113 Z2558 113),(R Z6719 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3613,(R (R Z7572 u40 40) u88 88),Z354⟩,⟨Z1193,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1193,Z1193⟩,⟨Z1833,Z5785,Z1833,Z1833⟩,⟨Z2759,Z6893,Z2759,Z2759⟩⟩,⟨⟨Z565,Z3854,(R Z7689 u92 92),Z565⟩,⟨Z1325,(R (R Z5132 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2047,Z6176,Z2047,Z2047⟩,⟨Z2958,(R Z7025 u40 40),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3210 u118 118) u128 128),(R Z7242 u40 40),(R u65 Z66 65)⟩,⟨Z980,Z4680,Z980,Z980⟩,⟨Z1521,Z5324,Z1521,Z1521⟩,⟨(R u109 Z2323 109),(R Z6494 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z263,Z3489,Z7454,Z263⟩,⟨Z1105,(R (R Z4911 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u16 Z1631 16),(R Z5521 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2617 113),(R Z6783 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3680,Z7600,(R Z402 u88 88)⟩,⟨Z1213,(R (R Z5080 u14 14) u78 78),Z1213,Z1213⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨Z2816,Z6935,Z2816,Z2816⟩⟩,⟨⟨(R u45 Z637 45),Z4004,(R (R Z7735 u40 40) u92 92),(R u45 Z637 45)⟩,⟨Z1353,(R (R Z5154 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2100 u112 112),Z6306,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2985,(R Z7078 u118 118),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3271 64),(R Z7287 u118 118),(R u65 Z127 65)⟩,⟨Z999,(R (R Z4760 u14 14) u78 78),Z999,Z999⟩,⟨(R (R Z1566 u78 78) u93 93),Z5378,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2495 49),(R Z6562 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z296,Z3525,Z7498,Z296⟩,⟨(R (R Z1143 u88 88) u118 118),Z4954,(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),Z5584,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨Z2666,(R (R Z6823 u40 40) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z474,Z3722,(R Z7640 u88 88),Z474⟩,⟨Z1260,(R (R Z5098 u14 14) u78 78),Z1260,Z1260⟩,⟨(R u109 Z1931 109),Z6044,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2836,(R Z6959 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4149 u14 14) u78 78),(R (R Z7764 u92 92) u118 118),(R u16 Z782 16)⟩,⟨Z1401,(R (R Z5177 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2201,Z6350,Z2201,Z2201⟩,⟨(R u43 Z3018 43),(R Z7124 u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3099 u128 128),Z7194,(R u1 Z14 1)⟩,⟨Z908,Z4244,(R Z7834 u40 40),Z908⟩,⟨Z1426,Z5216,Z1426,Z1426⟩,⟨(R u107 Z2236 107),Z6418,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z182,Z3351,(R Z7419 u118 118),Z182⟩,⟨Z1042,Z4803,Z1042,Z1042⟩,⟨Z1587,Z5431,Z1587,Z1587⟩,⟨(R u49 Z2526 49),Z6644,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z336,Z3582,Z7534,Z336⟩,⟨Z1166,Z5032,Z1166,Z1166⟩,⟨Z1777,Z5669,Z1777,Z1777⟩,⟨(R u113 Z2719 113),(R Z6863 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3816,(R (R Z7669 u88 88) u118 118),(R u43 Z522 43)⟩,⟨Z1312,(R (R Z5119 u14 14) u78 78),Z1312,Z1312⟩,⟨(R (R Z2017 u40 40) u47 47),Z6120,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6992 u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3169 64),(R Z7227 u88 88),(R u1 Z38 1)⟩,⟨Z954,Z4420,Z954,Z954⟩,⟨Z1472,(R Z5267 u93 93),Z1472,Z1472⟩,⟨(R u45 Z2311 45),(R Z6458 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3413,Z7439,(R u1 Z206 1)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4867,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1618,Z5482,Z1618,Z1618⟩,⟨(R u49 Z2587 49),(R Z6736 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z359,Z3635,(R Z7582 u40 40),Z359⟩,⟨(R Z1197 u88 88),(R (R Z5066 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1858 u40 40) u44 44),Z5832,(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨Z2796,Z6904,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z582 16),Z3868,(R Z7695 u92 92),(R u16 Z582 16)⟩,⟨Z1329,(R (R Z5137 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2079,(R Z6188 u88 88),Z2079,Z2079⟩,⟨Z2966,(R Z7041 u88 88),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3237 u47 47),(R Z7249 u92 92),(R u65 Z70 65)⟩,⟨(R Z986 u81 81),Z4732,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1528,Z5330,Z1528,Z1528⟩,⟨(R u109 Z2327 109),Z6504,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z270,Z3496,Z7458,Z270⟩,⟨Z1109,(R (R Z4915 u14 14) u78 78),Z1109,Z1109⟩,⟨(R u64 (R u16 Z1635 16) 64),Z5531,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2648,(R Z6796 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z406,Z3686,Z7607,Z406⟩,⟨Z1218,(R (R Z5085 u14 14) u78 78),Z1218,Z1218⟩,⟨Z1885,Z5994,Z1885,Z1885⟩,⟨Z2820,(R Z6942 u118 118),Z2820,Z2820⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4056,(R Z7739 u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨Z1361,(R (R Z5162 u14 14) u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6314,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2989,Z7086,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z148,(R u64 (R u48 Z3278 48) 64),Z7400,Z148⟩,⟨Z1003,(R (R Z4766 u14 14) u78 78),Z1003,Z1003⟩,⟨(R (R Z1570 u78 78) u93 93),Z5401,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2505 49),(R Z6580 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3547,(R (R Z7506 u40 40) u88 88),Z300⟩,⟨Z1148,Z4962,Z1148,Z1148⟩,⟨Z1678,Z5595,Z1678,Z1678⟩,⟨Z2670,Z6837,Z2670,Z2670⟩⟩,⟨⟨(R Z484 u14 14),Z3739,(R (R (R Z7646 u40 40) u88 88) u92 92),(R Z484 u14 14)⟩,⟨Z1276,(R (R Z5102 u14 14) u78 78),Z1276,Z1276⟩,⟨(R (R Z1964 u40 40) u46 46),(R Z6056 u88 88),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨Z2840,Z6963,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4160 u14 14) u78 78),Z7777,(R u16 Z794 16)⟩,⟨(R Z1408 u92 92),(R (R Z5182 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2205,(R Z6364 u92 92),Z2205,Z2205⟩,⟨(R u107 Z3033 107),(R Z7134 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3103 u92 92) u128 128),Z7199,(R u65 Z21 65)⟩,⟨Z923,Z4312,(R Z7844 u118 118),Z923⟩,⟨Z1431,Z5223,Z1431,Z1431⟩,⟨(R u107 Z2240 107),(R Z6426 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z187,Z3357,(R Z7425 u88 88),Z187⟩,⟨Z1062,Z4818,Z1062,Z1062⟩,⟨Z1591,Z5435,Z1591,Z1591⟩,⟨(R u49 Z2530 49),(R Z6664 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z346,Z3591,(R Z7552 u40 40),Z346⟩,⟨Z1185,Z5052,Z1185,Z1185⟩,⟨Z1781,Z5706,Z1781,Z1781⟩,⟨(R Z2731 u118 118),(R Z6872 u40 40),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u107 Z547 107),Z3823,(R (R Z7676 u40 40) u88 88),(R u107 Z547 107)⟩,⟨Z1316,(R (R Z5124 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2026,Z6134,Z2026,Z2026⟩,⟨Z2916,(R Z6999 u92 92),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3183 u46 46),(R Z7231 u88 88),(R u1 Z42 1)⟩,⟨Z959,Z4476,Z959,Z959⟩,⟨Z1477,Z5281,Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R Z6466 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3437,(R Z7444 u92 92),(R u65 Z227 65)⟩,⟨Z1097,Z4900,Z1097,Z1097⟩,⟨(R Z1622 u93 93),Z5503,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2602 113),Z6751,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3652,(R Z7588 u92 92),(R u16 Z367 16)⟩,⟨Z1203,(R (R Z5071 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1866,Z5870,Z1866,Z1866⟩,⟨Z2806,Z6908,Z2806,Z2806⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3878,Z7716,(R (R Z612 u80 80) u92 92)⟩,⟨Z1339,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1339,Z1339⟩,⟨Z2087,(R Z6218 u118 118),Z2087,Z2087⟩,⟨Z2972,Z7068,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3260 u128 128),(R Z7255 u92 92),(R u1 Z89 1)⟩,⟨Z991,(R (R Z4751 u14 14) u78 78),Z991,Z991⟩,⟨Z1537,Z5343,Z1537,Z1537⟩,⟨(R u109 Z2363 109),(R Z6536 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z277,Z3503,Z7466,Z277⟩,⟨Z1113,(R (R Z4920 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u64 Z1640 64),(R Z5541 u93 93),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2653,(R Z6806 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z434 65),Z3710,Z7625,(R u65 Z434 65)⟩,⟨Z1222,(R (R Z5089 u14 14) u78 78),Z1222,Z1222⟩,⟨Z1889,(R Z6008 u40 40),Z1889,Z1889⟩,⟨Z2827,Z6948,Z2827,Z2827⟩⟩,⟨⟨Z762,Z4108,(R (R Z7748 u40 40) u92 92),Z762⟩,⟨Z1371,(R (R Z5168 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2155,Z6324,Z2155,Z2155⟩,⟨Z2994,Z7098,Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z164,(R u64 (R u48 Z3283 48) 64),Z7404,Z164⟩,⟨Z1007,Z4772,Z1007,Z1007⟩,⟨Z1575,Z5413,Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z6592,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z316,Z3555,(R Z7510 u88 88),Z316⟩,⟨Z1152,Z4969,Z1152,Z1152⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5608,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2674,(R Z6843 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z495,Z3767,(R (R Z7650 u88 88) u92 92),Z495⟩,⟨Z1284,(R (R Z5106 u14 14) u78 78),Z1284,Z1284⟩,⟨Z1976,Z6068,Z1976,Z1976⟩,⟨(R u64 Z2845 64),(R Z6971 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4176 u14 14) u78 78),(R Z7784 u40 40),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1414,(R (R Z5190 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u43 Z2223 43),(R Z6380 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z7140,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3115 45),(R Z7211 u118 118),(R u65 Z27 65)⟩,⟨Z928,Z4340,Z928,Z928⟩,⟨Z1435,Z5234,Z1435,Z1435⟩,⟨(R u107 Z2272 107),(R Z6436 u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z191,Z3375,(R (R Z7430 u88 88) u118 118),Z191⟩,⟨Z1067,Z4826,Z1067,Z1067⟩,⟨Z1604,Z5445,Z1604,Z1604⟩,⟨(R u113 Z2551 113),(R Z6694 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z350,Z3599,(R (R Z7568 u88 88) u92 92),Z350⟩,⟨Z1189,(R (R Z5058 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u107 Z1815 107),(R Z5747 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2754,(R Z6889 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z556 107),Z3842,(R (R Z7682 u88 88) u118 118),(R u107 Z556 107)⟩,⟨Z1320,(R (R Z5128 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2041,(R Z6148 u40 40),Z2041,Z2041⟩,⟨(R u113 Z2937 113),(R Z7005 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3206 u118 118) u128 128),(R Z7235 u88 88),(R u65 Z62 65)⟩,⟨Z968,Z4584,Z968,Z968⟩,⟨Z1490,Z5310,Z1490,Z1490⟩,⟨(R u109 Z2319 109),(R (R Z6480 u88 88) u118 118),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3465,(R (R Z7449 u92 92) u118 118),(R u65 Z237 65)⟩,⟨Z1101,(R (R Z4907 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1626,Z5513,Z1626,Z1626⟩,⟨(R u113 Z2612 113),(R Z6760 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z386,Z3660,(R (R Z7593 u92 92) u118 118),Z386⟩,⟨Z1207,(R (R Z5075 u14 14) u78 78),Z1207,Z1207⟩,⟨Z1875,Z5956,Z1875,Z1875⟩,⟨Z2810,Z6915,Z2810,Z2810⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3884,(R Z7727 u118 118),(R (R Z616 u80 80) u92 92)⟩,⟨Z1343,(R (R Z5149 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2096 u112 112),Z6298,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2978,(R Z7072 u92 92),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3265 64),Z7269,(R u65 Z115 65)⟩,⟨Z995,(R (R Z4755 u14 14) u78 78),Z995,Z995⟩,⟨Z1556,Z5353,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6552 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z289,Z3519,(R Z7489 u88 88),Z289⟩,⟨Z1127,Z4946,Z1127,Z1127⟩,⟨(R u64 (R u16 Z1644 16) 64),Z5568,(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2662,(R Z6812 u40 40),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z449 65),Z3716,(R Z7635 u88 88),(R u65 Z449 65)⟩,⟨Z1226,(R (R Z5093 u14 14) u78 78),Z1226,Z1226⟩,⟨(R u109 Z1918 109),Z6032,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2831,Z6954,Z2831,Z2831⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4136 u14 14) u78 78),(R (R Z7759 u92 92) u118 118),(R Z773 u80 80)⟩,⟨Z1383,(R (R Z5172 u14 14) u78 78),Z1383,Z1383⟩,⟨(R (R Z2178 u44 44) u46 46),(R Z6336 u118 118),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨Z2998,(R Z7110 u88 88),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z172,Z3321,Z7408,Z172⟩,⟨Z1019,Z4789,Z1019,Z1019⟩,⟨Z1579,Z5417,Z1579,Z1579⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3566,(R Z7523 u92 92),Z328⟩,⟨Z1156,Z4988,Z1156,Z1156⟩,⟨Z1745,Z5629,Z1745,Z1745⟩,⟨Z2678,Z6849,Z2678,Z2678⟩⟩,⟨⟨Z505,Z3795,(R Z7655 u88 88),Z505⟩,⟨(R Z1304 u81 81),(R (R Z5111 u14 14) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z1990 u118 118),Z6084,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2853,(R Z6975 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4184 u14 14) u78 78),(R Z7792 u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1418,Z5196,Z1418,Z1418⟩,⟨(R u107 Z2227 107),Z6396,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,Z7149,Z3052,Z3052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37945 ok37945)
