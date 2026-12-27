import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s44548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 62129856946225) (lf 1004410480854859824) (lf 57349)) (node (lf 10330428896601853558792) (lf 3391829) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134152566636692) (lf 9297870665461944008728) (lf 134152566636692) (lf 134152566636692)) (node (lf 8117540287063797563540) (lf 1135030262943416416) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 22541666230281) (lf 7986798647) (lf 8560081958509419560968) (lf 22541666230281)) (node (lf 1351843) (lf 756683904920084496) (lf 1351843) (lf 1351843)) (node (lf 4362592313) (lf 11274616860) (lf 4362592313) (lf 4362592313)) (node (lf 2056415) (lf 123158993305676) (lf 2056415) (lf 2056415))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 936842191719497770) (lf 7527046280383705464964)) (node (lf 128104447402149) (lf 12214255651) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 1144052852273938460) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925283) (lf 122606285029384) (lf 1925283) (lf 1925283))) (node (node (lf 6493974569610265067656) (lf 3244331) (lf 855781789896474674) (lf 6493974569610265067656)) (node (lf 62125695639569) (lf 92368640737296) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191291231262545068174) (lf 112161460944936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960235) (lf 116010289201200) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1335435) (lf 16175194345) (lf 122609505796152) (lf 1335435)) (node (lf 2080612379) (lf 3539297) (lf 2080612379) (lf 2080612379)) (node (lf 100617327796375) (lf 1135001674298916888) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 7379562419573154644020) (lf 1777875) (lf 1777875))) (node (node (lf 92919001325701) (lf 8523849851) (lf 792721504743063564) (lf 92919001325701)) (node (lf 125906229502117) (lf 100066497314844) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 819754091852234780) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 138554572243056) (lf 6241820701) (lf 6241820701))) (node (node (lf 87420906365067) (lf 3260685) (lf 1062953976402378814) (lf 87420906365067)) (node (lf 1342130965958639626) (lf 14228414548) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1663051) (lf 98966650126366) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 1099000913752653832) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944596496403) (lf 3178809) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751766697) (lf 1080958478233501712) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843418185) (lf 7600977385056530694184) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788193594314408036) (lf 950356289404665892) (lf 13429788193594314408036) (lf 13429788193594314408036)))) (node (node (node (lf 9463472261) (lf 16577880243) (lf 1062972121565462608) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 3260781) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 31339638497305) (lf 109961363914776) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 116560447045686) (lf 6510288981) (lf 6510288981))) (node (node (lf 5033271307) (lf 16980549869) (lf 1098956382189060110) (lf 5033271307)) (node (lf 100616656707719) (lf 94568940027934) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 15033171996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827023) (lf 8265096213702441074752) (lf 1827023) (lf 1827023))) (node (node (lf 7600770206283894702214) (lf 3227925) (lf 9002812838871671652388) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 17046986878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 139648580960286) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 1071979316256817164) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 3408193) (lf 99516071190661) (lf 99516071190661)) (node (lf 133602945179827) (lf 138548129792016) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573265) (lf 918833291573428276) (lf 123709085573265) (lf 123709085573265)) (node (lf 130307497500845) (lf 1004410480183771174) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 4765048839) (lf 16980549861) (lf 936836692550746120) (lf 4765048839)) (node (lf 123705863954585) (lf 3449251) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356211743) (lf 8855392002071987912728) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 112163071557696) (lf 761931) (lf 761931))) (node (node (lf 15944059559941) (lf 2089201) (lf 9002812830075578630164) (lf 15944059559941)) (node (lf 57728185999399) (lf 11275624488) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 1144024264971190300) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 8855365009061525962828) (lf 876647) (lf 876647))) (node (node (lf 88520417992845) (lf 3178789) (lf 8707800042780114944038) (lf 88520417992845)) (node (lf 16040419495) (lf 684626310076760080) (lf 16040419495) (lf 16040419495)) (node (lf 8707800064226900869260) (lf 6715425583125804515368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282128667113555558440) (lf 1004393986301149204) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2080563207) (lf 3457353) (lf 2080563207) (lf 2080563207)) (node (lf 3825639461) (lf 810731499300290584) (lf 3825639461) (lf 3825639461)) (node (lf 8855446076609772716176) (lf 15033794656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503521126143666995278) (lf 1004410480452206634) (lf 13503521126143666995278) (lf 13503521126143666995278))))) (node (node (node (node (lf 155655) (lf 62129722695761) (lf 1044957720908464176) (lf 155655)) (node (lf 10330573028832560971784) (lf 3359063) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638441930791) (lf 7084306412609045069848) (lf 34638441930791) (lf 34638441930791)) (node (lf 729159) (lf 7084369478396991160372) (lf 729159) (lf 729159))) (node (node (lf 79790579942186610048679940) (lf 2023607) (lf 1044909887320424456) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 10939924496) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 1008898681950502940) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728667) (lf 116562057658446) (lf 1728667) (lf 1728667))) (node (node (lf 1171471) (lf 3326211) (lf 936845490254381104) (lf 1171471)) (node (lf 128104984289445) (lf 12885426211) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 7822176178857304195102) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 1004399483054063624) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7674638256168252850312) (lf 3178801) (lf 1062957271447273528) (lf 7674638256168252850312)) (node (lf 1369155862660448272) (lf 8264898028930557345808) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1712209) (lf 131952670539816) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 122608298491966) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 7158066364012550996100) (lf 132507057856721) (lf 130856849883192) (lf 7158066364012550996100)) (node (lf 2080595979) (lf 3260771) (lf 2080595979) (lf 2080595979)) (node (lf 1107989974220161190) (lf 7084360455804573614104) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777815) (lf 8265006135112823734324) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 17114833147) (lf 7674638245168773726220) (lf 110511187435657)) (node (lf 8412526037914533249156) (lf 1335324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734143692805) (lf 1135006070465789980) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101305045) (lf 7822320312737077985344) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731956871) (lf 3244303) (lf 1062963872007028816) (lf 9731956871)) (node (lf 97318390292645) (lf 15033720928) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 100066161770526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 1004392886252634124) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 3326265) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 98965710602256) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418129) (lf 7822347321140702724136) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 1004410480049553444) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 10000375941) (lf 68727329415253) (lf 1099005867393450088) (lf 10000375941)) (node (lf 88521357615255) (lf 3342703) (lf 88521357615255) (lf 88521357615255)) (node (lf 11511056563710617616408) (lf 123155503644696) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288921) (lf 139650191573046) (lf 6510288921) (lf 6510288921))) (node (node (lf 9597722763) (lf 69826975227967) (lf 792721505279934484) (lf 9597722763)) (node (lf 15503515783) (lf 10603487262) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 900825483422728220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 9371954901322555981888) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854089) (lf 3424537) (lf 1062939679261130788) (lf 26939175854089)) (node (lf 11879669927) (lf 954870336271843392) (lf 11879669927) (lf 11879669927)) (node (lf 100344237589254090412032012) (lf 8855392005370522796062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 1004393985898496014) (lf 15638257863) (lf 15638257863))) (node (node (lf 810731505810817156) (lf 3522881) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1089971177462849698) (lf 7600959357463881646096) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 114912724066449) (lf 12215222326) (lf 114912724066449) (lf 114912724066449)) (node (lf 8855504637150434525356) (lf 1062972118746890278) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 13355786375) (lf 16443547829) (lf 6567779555349635563528) (lf 13355786375)) (node (lf 123705863905425) (lf 3391869) (lf 123705863905425) (lf 123705863905425)) (node (lf 1432179870104207390) (lf 9298167903037351002136) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1007699) (lf 131954281152576) (lf 1007699) (lf 1007699))) (node (node (lf 81000833945388945089052676) (lf 2072801) (lf 747687708834709540) (lf 81000833945388945089052676)) (node (lf 57727649128485) (lf 1409059) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 1080976068271767580) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 8855392031758801862734) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114908697059465) (lf 3309861) (lf 9002947950159027896362) (lf 114908697059465)) (node (lf 12819161231) (lf 94567663894544) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 7527082322370501181480) (lf 1695823) (lf 1695823)) (node (lf 15638241481) (lf 116008409301012) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671562903) (lf 3244363) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864357) (lf 900803493189877784) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 1080969475228827712) (lf 1745107) (lf 1745107)) (node (lf 16175194347) (lf 1044957720505810986) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 1138821) (lf 13577312605488510992464) (lf 122607492333618) (lf 1138821)) (node (lf 119307817394313) (lf 3391835) (lf 119307817394313) (lf 119307817394313)) (node (lf 65424767508519) (lf 9297915701458217795608) (lf 65424767508519) (lf 65424767508519)) (node (lf 974931) (lf 109963242962996) (lf 974931) (lf 974931))) (node (node (lf 92918464454791) (lf 16577896681) (lf 7674728314962298044424) (lf 92918464454791)) (node (lf 88255274414891845003001860) (lf 107212584484888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624206496) (lf 100067101294620) (lf 106115624206496) (lf 106115624206496)) (node (lf 9224371956932425629850) (lf 139651802185806) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 43431850270727) (lf 3383707) (lf 97867272749106) (lf 43431850270727)) (node (lf 8560081976655523119240) (lf 13422362659) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668971721) (lf 900814494077878302) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258181) (lf 936823494854443016) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422773267) (lf 3162419) (lf 7674728344649111994430) (lf 3422773267)) (node (lf 12953460909) (lf 819749699845537808) (lf 12953460909) (lf 12953460909)) (node (lf 44535523155985) (lf 7527136365566029725736) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224444023324234301610) (lf 127558315409512) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 2483101701) (lf 16175145169) (lf 950373883335802942) (lf 2483101701)) (node (lf 15944730714125) (lf 3211625) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 8855247886883911794712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 9298077846437966217268) (lf 1827015) (lf 1827015))) (node (node (lf 7379382255801213173892) (lf 17114816747) (lf 7231979437793722482700) (lf 7379382255801213173892)) (node (lf 10846928731713944436742) (lf 112163272884252) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681079912863791333380) (lf 1008906378532012060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 7600977398250670227520) (lf 16980353237) (lf 16980353237))) (node (node (lf 13892722831) (lf 3408145) (lf 747687701855387684) (lf 13892722831)) (node (lf 130303739125925) (lf 16107462768) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 105563719991326) (lf 15772278987) (lf 15772278987)) (node (lf 16443547813) (lf 1004399483322499084) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509573) (lf 3277117) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607889) (lf 9371765723749927010320) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 9298113868637915480104) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307900154029) (lf 1062972118612672548) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221666949) (lf 13724904574675183108148) (lf 7674476113383164837896) (lf 13221666949)) (node (lf 105014166282383) (lf 3482023) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389140533) (lf 7822284261949826400280) (lf 8389140533) (lf 8389140533)) (node (lf 1777877) (lf 9298086854736732602422) (lf 1777877) (lf 1777877))) (node (node (lf 10403045515) (lf 14093884494345342271550) (lf 1098966279941685268) (lf 10403045515)) (node (lf 26940786663461) (lf 864780749256523806) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528711) (lf 1080969471201902620) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457315920) (lf 8855355999663247949896) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 44531361882121) (lf 3391773) (lf 8707800041680603316260) (lf 44531361882121)) (node (lf 12819243175) (lf 1080976073842098252) (lf 12819243175) (lf 12819243175)) (node (lf 130305886871693) (lf 9298239963929923944478) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 122605076414478) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087250813060) (lf 3227973) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482805) (lf 8265060158517142978576) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1080963977670688822) (lf 123709085524113) (lf 123709085524113)) (node (lf 1957999) (lf 1004399485335765034) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13356032135) (lf 139104664330421) (lf 9002749773083725561864) (lf 13356032135)) (node (lf 1008894837821472912) (lf 3383707) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953575583) (lf 9372080980121890029592) (lf 12953575583) (lf 12953575583)) (node (lf 1007643) (lf 113263120072776) (lf 1007643) (lf 1007643))) (node (node (lf 112709673787531) (lf 1974465) (lf 936838893184614436) (lf 112709673787531)) (node (lf 31339370061833) (lf 107215270019136) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 1144027563506122780) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 9371954912317672259668) (lf 1876163) (lf 1876163))) (node (node (lf 97316510998665) (lf 3227943) (lf 936845484885475376) (lf 97316510998665)) (node (lf 855780697633505422) (lf 927820693310242832) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465414) (lf 9297969753449839362088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638012073) (lf 1044957719029415956) (lf 15638012073) (lf 15638012073))) (node (node (lf 12282159251) (lf 3440973) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 1080947480969052184) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1135017068803883080) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 1071979318270083114) (lf 16040943823) (lf 16040943823))))) (node (node (node (node (lf 1138823) (lf 13577312604388730732592) (lf 122608297689144) (lf 1138823)) (node (lf 972861642219094152) (lf 3440993) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 927836091439497240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 123157382692916) (lf 974919) (lf 974919))) (node (node (lf 110512261111943) (lf 16443580633) (lf 9002947931467330224136) (lf 110512261111943)) (node (lf 125905692598437) (lf 13087473688) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 123156845821980) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 139652204838996) (lf 8389402717) (lf 8389402717))) (node (node (lf 9961376916589078724614) (lf 3293449) (lf 127554087092280) (lf 9961376916589078724614)) (node (lf 163830118498314) (lf 13690830915) (lf 163830118498314) (lf 163830118498314)) (node (lf 8560226109437932765320) (lf 1080958479173025822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 1044957718224109576) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3309875) (lf 8781587035567761784900) (lf 12013707411)) (node (lf 11879653521) (lf 918828891647868944) (lf 11879653521) (lf 11879653521)) (node (lf 62128917192783) (lf 9298023796645367906344) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930661) (lf 134155385176180) (lf 68727060930661) (lf 68727060930661)))) (node (node (node (lf 4630618117) (lf 8255348851) (lf 1071979319612260414) (lf 4630618117)) (node (lf 10478164980977407000588) (lf 3342697) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558553) (lf 8264961083723387158552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 105565330604086) (lf 1630359) (lf 1630359))) (node (node (lf 7379454317793767399556) (lf 8389615725) (lf 792721504877281294) (lf 7379454317793767399556)) (node (lf 10847144912192639614982) (lf 131954482479132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 13422362652) (lf 125907840344261) (lf 125907840344261)) (node (lf 778319) (lf 8265069192104676802624) (lf 778319) (lf 778319))) (node (node (lf 10671480967) (lf 3391763) (lf 792723698129174564) (lf 10671480967)) (node (lf 130304007577741) (lf 16912769148) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 116558836432926) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944167) (lf 1004410478438940684) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840616371454885892) (lf 3211583) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11289920813158069854242) (lf 113259361976336) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 114912858316945) (lf 9372080988917983051816) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104396091565) (lf 1004396186532397094) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 1006706695) (lf 16443662549) (lf 6493920521460625080328) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 3228021) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 173731159212084) (lf 9298059816646293913624) (lf 173731159212084) (lf 173731159212084)) (node (lf 15101272217) (lf 9371954895824997842998) (lf 15101272217) (lf 15101272217))) (node (node (lf 7453250302387237781643) (lf 17114718399) (lf 9002749779680795328532) (lf 7453250302387237781643)) (node (lf 31339370061863) (lf 1134996726899245086) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 954873077803057180) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 8855392028460266979400) (lf 843877) (lf 843877))) (node (node (lf 10035389090457605750796) (lf 3440927) (lf 7674638259462424887334) (lf 10035389090457605750796)) (node (lf 16040583345) (lf 1080987066810892384) (lf 16040583345) (lf 16040583345)) (node (lf 130305886822541) (lf 918828893258481704) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227497) (lf 1062972117136277518) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1677910023) (lf 3211591) (lf 1677910023) (lf 1677910023)) (node (lf 3557187621) (lf 8855446040869469945872) (lf 3557187621) (lf 3557187621)) (node (lf 8265082710607389065360) (lf 13423181896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856897103) (lf 122606955462698) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 22541666164743) (lf 8523800691) (lf 8560036922513145774088) (lf 22541666164743)) (node (lf 303139) (lf 3506559) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 10603446300) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810635) (lf 138551887888456) (lf 1810635) (lf 1810635))) (node (node (lf 112711552868493) (lf 3187075) (lf 91270202982438) (lf 112711552868493)) (node (lf 89462576903014139050622984) (lf 12080930868) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485877768) (lf 1135030259721961500) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892547) (lf 122606553030692) (lf 1892547) (lf 1892547))) (node (node (lf 97317584773257) (lf 3457321) (lf 7674701315354766327856) (lf 97317584773257)) (node (lf 1071961176731336846) (lf 6198817656675055681552) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644899552838074382) (lf 9297978760649094119464) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 122606553661476) (lf 7315742763) (lf 7315742763))) (node (node (lf 6715326495144419672198) (lf 3440975) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 99517749035156) (lf 6641539518842936737816) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726248130400632852) (lf 1144027566593523790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017742) (lf 116010288349232) (lf 9372026984762366017742) (lf 9372026984762366017742)))))) (node (node (node (node (node (lf 90117) (lf 62129856913489) (lf 950373882396278832) (lf 90117)) (node (lf 10330573011789929414664) (lf 3424597) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 6641584554839210524696) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1144037462198173792) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 40133852274697) (lf 2023667) (lf 7674647250169005228040) (lf 40133852274697)) (node (lf 1368227) (lf 756683906732064784) (lf 1368227) (lf 1368227)) (node (lf 4362592305) (lf 864783491727163420) (lf 4362592305) (lf 4362592305)) (node (lf 1826971) (lf 131955086458956) (lf 1826971) (lf 1826971))) (node (node (lf 918828891648401546) (lf 3260675) (lf 96767761121328) (lf 918828891648401546)) (node (lf 128104984289447) (lf 12215148598) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 6715371534432717832222) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 1004392885984198664) (lf 1990851) (lf 1990851))) (node (node (lf 7674566190327676371080) (lf 3260715) (lf 1098976173398360114) (lf 7674566190327676371080)) (node (lf 62126769446929) (lf 7527028265980833103888) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092566125297806) (lf 113260972589096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846266603) (lf 122607358967856) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 1597579) (lf 132507192074417) (lf 127558314950712) (lf 1597579)) (node (lf 1946378259) (lf 3162467) (lf 1946378259) (lf 1946378259)) (node (lf 105015642742935) (lf 1144008873553674264) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 7527136372163099492404) (lf 1827033) (lf 1827033))) (node (node (lf 110511187370117) (lf 8389615731) (lf 87970325921804) (lf 110511187370117)) (node (lf 6641602578041397330052) (lf 100060054863900) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 12080021532) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 139654083887216) (lf 8389369933) (lf 8389369933))) (node (node (lf 9731956875) (lf 3293453) (lf 1098982773421408318) (lf 9731956875)) (node (lf 11611234443) (lf 14227767363) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 7084360459103108497438) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 1004380791624548364) (lf 16443580645) (lf 16443580645))) (node (node (lf 46730922074131) (lf 3211577) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318390276241) (lf 1135001673762045968) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535388905489) (lf 8265060171711282511912) (lf 44535388905489) (lf 44535388905489)) (node (lf 13429734148749317144652) (lf 1004399484933111844) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 10000343173) (lf 16846315699) (lf 1071979320820219984) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 3342701) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953443865) (lf 112160387203096) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 123157516910646) (lf 5973385289) (lf 5973385289))) (node (node (lf 1812062219) (lf 1139548161054703836) (lf 8707800029585975410702) (lf 1812062219)) (node (lf 127005875314855) (lf 107213927727134) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 16107044892) (lf 117111747289221) (lf 117111747289221)) (node (lf 2089183) (lf 9298113881832055013440) (lf 2089183) (lf 2089183))) (node (node (lf 1187857) (lf 3277077) (lf 855774093315080228) (lf 1187857)) (node (lf 1062946280693907596) (lf 17046683715) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59929625468997) (lf 9298059819944828796958) (lf 59929625468997) (lf 59929625468997)) (node (lf 6912794663) (lf 1099000914021089292) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 3440961) (lf 117108257235077) (lf 117108257235077)) (node (lf 133602810945683) (lf 139647641436176) (lf 133602810945683) (lf 133602810945683)) (node (lf 132505178595473) (lf 954862088592457780) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104127393965) (lf 950373881725190182) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 9597689991) (lf 16980549845) (lf 1044923083607834632) (lf 9597689991)) (node (lf 106113677910161) (lf 3187075) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956087) (lf 9298113859841822457880) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 113262583201856) (lf 1007709) (lf 1007709))) (node (node (lf 42333143965709) (lf 2089185) (lf 936830091722686484) (lf 42333143965709)) (node (lf 57727112241161) (lf 13087604776) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 927853678659469340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 8855446073854818779212) (lf 942183) (lf 942183))) (node (node (lf 114908697059469) (lf 3195173) (lf 8781587019075087368230) (lf 114908697059469)) (node (lf 12819193999) (lf 774702708455309328) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132620) (lf 98967321215016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 950352989795991572) (lf 15638257865) (lf 15638257865))) (node (node (lf 3691241495) (lf 3490121) (lf 3691241495) (lf 3691241495)) (node (lf 3825639445) (lf 819738698689249304) (lf 3825639445) (lf 3825639445)) (node (lf 696403) (lf 16107536496) (lf 696403) (lf 696403)) (node (lf 13503584177088541540430) (lf 950373881993625642) (lf 13503584177088541540430) (lf 13503584177088541540430))))) (node (node (node (node (lf 155659) (lf 62129722695729) (lf 1062972119417978928) (lf 155659)) (node (lf 84122774184073) (lf 3424599) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930775) (lf 7527028270378879615000) (lf 34638441930775) (lf 34638441930775)) (node (lf 974937) (lf 7822239241346715402292) (lf 974937) (lf 974937))) (node (node (lf 79791760605864921497911300) (lf 16577880247) (lf 7231979435594699227144) (lf 79791760605864921497911300)) (node (lf 10773132748219717271556) (lf 9664225296) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575601) (lf 1134999473395925020) (lf 12953575601) (lf 12953575601)) (node (lf 2056395) (lf 123159127523406) (lf 2056395) (lf 2056395))) (node (node (lf 17043571204107) (lf 3350935) (lf 1044931881311469616) (lf 17043571204107)) (node (lf 128104447385737) (lf 12886237248) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 9297915704756752678942) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069))) (node (node (lf 7674638256168252833928) (lf 3211569) (lf 1044949469739221048) (lf 7674638256168252833928)) (node (lf 1369155863667154960) (lf 8855193839290336739344) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523156041) (lf 138549740404776) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 122608701145156) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1089541) (lf 132507057856689) (lf 134154579509304) (lf 1089541)) (node (lf 10671579283) (lf 3309923) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974220161174) (lf 7527082313574408159256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728711) (lf 9371810779537410097204) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 16980599027) (lf 882782497342423052) (lf 110512261177481)) (node (lf 8412526040113556504708) (lf 548892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1144013269854748700) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037))) (node (node (lf 113809185431687) (lf 3293455) (lf 1071971071261786192) (lf 113809185431687)) (node (lf 97318390292621) (lf 15033172035) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 7084369466302363254814) (lf 13893214411) (lf 13893214411)) (node (lf 15906676933) (lf 1004393985764278284) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 8855247882485865283600) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 8265069178910537269288) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 950373881590972452) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 11074117765) (lf 68727329300565) (lf 1071986468652433516) (lf 11074117765)) (node (lf 88521357615247) (lf 3375473) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511025036863824265240) (lf 131951596797976) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973286937) (lf 7822284278442500816950) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403029131) (lf 14093884496544902529118) (lf 801728704534691860) (lf 10403029131)) (node (lf 127005875298439) (lf 10940039198) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 927847081589604380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 9372081002112122585152) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898505) (lf 3473689) (lf 1098968476816965668) (lf 44531361898505)) (node (lf 12819243179) (lf 1008913531800387648) (lf 12819243179) (lf 12819243179)) (node (lf 100344827885064449117683724) (lf 9298113863140357341214) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 950352989393338382) (lf 15638257831) (lf 15638257831))) (node (node (lf 954846693886673028) (lf 3547567) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929043885775664726162) (lf 8265042144118633463824) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 900819992575541302) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368015970476) (lf 1071979318001647654) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 11208351879) (lf 16443416757) (lf 738665109437841416) (lf 11208351879)) (node (lf 123708011454617) (lf 3416479) (lf 123708011454617) (lf 123708011454617)) (node (lf 1432213955031851062) (lf 9371954879332323426328) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 679963) (lf 138551351017536) (lf 679963) (lf 679963))) (node (node (lf 9887797105876965343236) (lf 2072769) (lf 792723705108496420) (lf 9887797105876965343236)) (node (lf 31338833158153) (lf 1409187) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 1144026463994478620) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 9298113889528636407886) (lf 1892581) (lf 1892581))) (node (node (lf 97317584773263) (lf 3326245) (lf 801737494453698608) (lf 97317584773263)) (node (lf 16040583335) (lf 9663905808) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 7822230227550390878248) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638241449) (lf 122605479067668) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268893319) (lf 3342667) (lf 10268893319) (lf 10268893319)) (node (lf 3557072917) (lf 918817891967795224) (lf 3557072917) (lf 3557072917)) (node (lf 1728707) (lf 918844286689706056) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 1062965521945559082) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1204357) (lf 13577312605488510992432) (lf 1004407182454145074) (lf 1204357)) (node (lf 720660063086346376) (lf 3318163) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307680295) (lf 9371702677753190219800) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 112162266251316) (lf 679959) (lf 679959))) (node (node (lf 110510650499207) (lf 2023657) (lf 8560226073697495678984) (lf 110510650499207)) (node (lf 10773348927598900822020) (lf 10200834072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 1409052) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 123159530176596) (lf 1810525) (lf 1810525))) (node (node (lf 43432789811215) (lf 3178761) (lf 1098976176351641650) (lf 43432789811215)) (node (lf 1044931881915957384) (lf 13422362691) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107132035209) (lf 927836091842150430) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 950373879711924232) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 3195187) (lf 8560172060188781084734) (lf 82814444134824463330082835)) (node (lf 11879686289) (lf 11543904272) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 7600923341861002149928) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 129756533358700) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630585349) (lf 16175145137) (lf 1004417078864248894) (lf 4630585349)) (node (lf 1946378261) (lf 3228009) (lf 1946378261) (lf 1946378261)) (node (lf 35737953558581) (lf 9371756720948718764056) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023647) (lf 8265096207105371308084) (lf 2023647) (lf 2023647))) (node (node (lf 7379454313395251101828) (lf 1144052860663513322) (lf 7674701295563557027852) (lf 7379454313395251101828)) (node (lf 10847144912192706764834) (lf 116559171977244) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681115941660810297348) (lf 1135007169977434140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353229) (lf 8265060184905422045248) (lf 16980353229) (lf 16980353229))) (node (node (lf 10671480971) (lf 3440913) (lf 7674593222366639472676) (lf 10671480971)) (node (lf 130303739125901) (lf 16107044931) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 109961766567966) (lf 13893197963) (lf 13893197963)) (node (lf 15369543845) (lf 122604942196748) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 3309885) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827363070096) (lf 105562780467216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912858317001) (lf 8855446054063609479208) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823949) (lf 1071979317867429924) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 13221798021) (lf 112434676543674628493180980) (lf 720654014831771656) (lf 13221798021)) (node (lf 8191075032088930599054) (lf 3506545) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389140509) (lf 8265006119719660945432) (lf 8389140509) (lf 8389140509)) (node (lf 14564368537) (lf 9298113876334496874550) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476787339) (lf 115457101795695841518534718) (lf 6567779561946705330196) (lf 11476787339)) (node (lf 31338833174565) (lf 878307491057238046) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912860231) (lf 1135012667535654940) (lf 6912860231) (lf 6912860231)) (node (lf 15101305041) (lf 9298077857433082495048) (lf 15101305041) (lf 15101305041))) (node (node (lf 44533509398541) (lf 3440925) (lf 8781587017975575740452) (lf 44533509398541)) (node (lf 11879637135) (lf 1144026468625399884) (lf 11879637135) (lf 11879637135)) (node (lf 130306155323589) (lf 9372080983420424912926) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 1004407180038225934) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 3260741) (lf 1237015) (lf 1237015)) (node (lf 3825639475) (lf 8855355968876922372112) (lf 3825639475) (lf 3825639475)) (node (lf 132505178546321) (lf 1135007173199233078) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826572574827) (lf 950357389318963242) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 7305658333200028598407) (lf 134705544077493) (lf 6494001586253917896712) (lf 7305658333200028598407)) (node (lf 1008911880453079192) (lf 3408255) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 756691601501437980) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 116561655005256) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112711552835723) (lf 1843393) (lf 1044925284241702948) (lf 112711552835723)) (node (lf 57728186064937) (lf 139649520484387) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 1135023662652096540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 9298239993616737894484) (lf 1876131) (lf 1876131))) (node (node (lf 114908697043081) (lf 3260711) (lf 1044931877552980016) (lf 114908697043081)) (node (lf 1071961176731369638) (lf 1008885487810871312) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100948774286038799349235726) (lf 100066832859176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855486620552901755048) (lf 1062972117538930708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546503) (lf 3457357) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573477) (lf 1134990677302804504) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1144024268058640456) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718439) (lf 1098994318964588586) (lf 17114718439) (lf 17114718439))))) (node (node (node (node (lf 1204359) (lf 132507192107241) (lf 116011630624824) (lf 1204359)) (node (lf 972865490711134344) (lf 3473761) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 93696104730989123407757334) (lf 954857689203769368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 131953475846196) (lf 581655) (lf 581655))) (node (node (lf 84122371432581) (lf 1908953) (lf 720654015100207116) (lf 84122371432581)) (node (lf 99517145063557) (lf 878307490654584856) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 131952938975260) (lf 1614019) (lf 1614019)) (node (lf 6510321693) (lf 131956428636256) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961593089371192508422) (lf 3178765) (lf 134151156957240) (lf 9961593089371192508422)) (node (lf 163834346430498) (lf 13691805772) (lf 163834346430498) (lf 163834346430498)) (node (lf 8560262138234951729288) (lf 1135001674701570078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 1062924286098563080) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013723795) (lf 3359031) (lf 9003056057440805912656) (lf 12013723795)) (node (lf 16174686377) (lf 927836090902626320) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412305) (lf 7527172394363048755240) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722662989) (lf 1004393987374891044) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 2483200005) (lf 7852679219) (lf 1099000917376532542) (lf 2483200005)) (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 9297978751853001097240) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 109963377180726) (lf 2023575) (lf 2023575))) (node (node (lf 1138699) (lf 8389566573) (lf 936836692953399310) (lf 1138699)) (node (lf 12282306727) (lf 138551552344092) (lf 12282306727) (lf 12282306727)) (node (lf 112713432342661) (lf 13690830876) (lf 112713432342661) (lf 112713432342661)) (node (lf 1040479) (lf 8855365002464456196160) (lf 1040479) (lf 1040479))) (node (node (lf 113810124955783) (lf 3424531) (lf 7674638258362913259556) (lf 113810124955783)) (node (lf 130303739076749) (lf 16912449603) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 123155906297886) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 1004417075508805644) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 3309887) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 116557896908816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 12081004596) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057627309) (lf 1004399485067329574) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 2617319431) (lf 16443662517) (lf 7674512142180183867400) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 3277173) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 173731159113756) (lf 9298077831044803428376) (lf 173731159113756) (lf 173731159113756)) (node (lf 1777865) (lf 9298239977124063477814) (lf 1777865) (lf 1777865))) (node (node (lf 1155085) (lf 9408965512754617893054) (lf 792714902036152340) (lf 1155085)) (node (lf 26940786663433) (lf 1134993975838007326) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 1008916274136809500) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 8855446071655795523656) (lf 876645) (lf 876645))) (node (node (lf 10035389090457605750792) (lf 3473695) (lf 8560081975002093977638) (lf 10035389090457605750792)) (node (lf 16040468623) (lf 1080987068958376032) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629901) (lf 954857690277511208) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129453998121) (lf 1071979316391034894) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691192343) (lf 3375433) (lf 3691192343) (lf 3691192343)) (node (lf 3557187605) (lf 9372080975723843518480) (lf 3557187605) (lf 3557187605)) (node (lf 8855378520966094717072) (lf 13691617356) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826572574799) (lf 950363986388828202) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 40133852209159) (lf 7986896951) (lf 7674611221371986198536) (lf 40133852209159)) (node (lf 319523) (lf 3539327) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 1134993975837704220) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 139651399532616) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835717) (lf 3195139) (lf 936839992696242214) (lf 112711552835717)) (node (lf 89464347826477860678582280) (lf 12080144436) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485861384) (lf 1144037459110920220) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892515) (lf 1004379691844468744) (lf 1892515) (lf 1892515))) (node (node (lf 114909770817673) (lf 3506473) (lf 7674728336952530599984) (lf 114909770817673)) (node (lf 1450033) (lf 774706006990241808) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 9371765736944066543656) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255299691) (lf 122606687879206) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253401) (lf 3457359) (lf 1253401) (lf 1253401)) (node (lf 134152566751396) (lf 6715326495137909162008) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510330671253) (lf 1008922876307046484) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 122607358115888) (lf 1974385) (lf 1974385)))))) (node (node (node (node (node (lf 155653) (lf 62129856913457) (lf 1004417077924724784) (lf 155653)) (node (lf 10330573028832560988180) (lf 3473749) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930803) (lf 6715371531134182948888) (lf 34638441930803) (lf 34638441930803)) (node (lf 9002984002601856041108) (lf 1135039059036438640) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 40134926016521) (lf 2089207) (lf 9002812823478508863496) (lf 40134926016521)) (node (lf 1400995) (lf 810727101253836816) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 900812289282998300) (lf 35738356228145) (lf 35738356228145)) (node (lf 1728715) (lf 138552156323916) (lf 1728715) (lf 1728715))) (node (node (lf 918828891447050372) (lf 3285391) (lf 855780696961564720) (lf 918828891447050372)) (node (lf 128104447402121) (lf 12214362166) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 92369580261406) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 950352988990685192) (lf 1990819) (lf 1990819))) (node (node (lf 7674638247921714299016) (lf 3309867) (lf 1098982770468175928) (lf 7674638247921714299016)) (node (lf 1369129474381381648) (lf 7600815242275805528080) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125265038) (lf 116559507521576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 14966587448) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1335443) (lf 16175194321) (lf 129749620514872) (lf 1335443)) (node (lf 1946378251) (lf 3195235) (lf 1946378251) (lf 1946378251)) (node (lf 135802505322663) (lf 6715425574329711493144) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 7600923348458071916596) (lf 1777863) (lf 1777863))) (node (node (lf 110512261111941) (lf 8523833459) (lf 882793497290637324) (lf 110512261111941)) (node (lf 8412526040113757855906) (lf 107214597963804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55530505183301) (lf 864790088797028380) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 139654889193596) (lf 6241755165) (lf 6241755165))) (node (node (lf 113809185431691) (lf 3162383) (lf 936856485370658884) (lf 113809185431691)) (node (lf 15772000427) (lf 14228676692) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 7822230222052832739358) (lf 7181295691) (lf 7181295691)) (node (lf 15638241477) (lf 1004384090159480844) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 3227961) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030833321) (lf 1144008873016803344) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 8855355982071061905448) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429788191944845590604) (lf 122606552809508) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 11074084997) (lf 9224480056519836713138) (lf 1062977070374420584) (lf 11074084997)) (node (lf 10551960982613777367054) (lf 3162479) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94298575369917379513745432) (lf 113259898847256) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 131953610063926) (lf 5973385241) (lf 5973385241))) (node (node (lf 2885804043) (lf 2089087) (lf 8781587005880947834894) (lf 2885804043)) (node (lf 12282290311) (lf 810734797835231262) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 16912449564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826975) (lf 9371900858127027437632) (lf 1826975) (lf 1826975))) (node (node (lf 9346855575561) (lf 3375385) (lf 936838887815708708) (lf 9346855575561)) (node (lf 1062944631225090188) (lf 17047249022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 9298077834343338311710) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 122606285078542) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 3473729) (lf 117110136316053) (lf 117110136316053)) (node (lf 133602945163411) (lf 9298023783451228373008) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556937) (lf 1080962878159061044) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167116) (lf 1004417077253636134) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 10134560903) (lf 16980549813) (lf 6125057697579801018376) (lf 10134560903)) (node (lf 123705863954577) (lf 3219847) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956063) (lf 9371900836136794882072) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 116561118134336) (lf 761883) (lf 761883))) (node (node (lf 42333143932933) (lf 2089153) (lf 1098959680723943444) (lf 42333143932933)) (node (lf 31339370061861) (lf 878307491728326696) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 954875276826345500) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 9298167931624653324364) (lf 843843) (lf 843843))) (node (node (lf 88520417992841) (lf 3227941) (lf 792726996664057898) (lf 88520417992841)) (node (lf 16040583339) (lf 83572547584016) (lf 16040583339) (lf 16040583339)) (node (lf 8707854107422429315212) (lf 7084360464600666636328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257833) (lf 1004396185324437524) (lf 15638257833) (lf 15638257833))) (node (node (lf 3691175943) (lf 3539273) (lf 3691175943) (lf 3691175943)) (node (lf 7852204085) (lf 10200776728) (lf 7852204085) (lf 7852204085)) (node (lf 942163) (lf 16912842876) (lf 942163) (lf 942163)) (node (lf 13503584176538450182222) (lf 1004417077522071594) (lf 13503584176538450182222) (lf 13503584176538450182222))))) (node (node (node (node (lf 77978150488493595035746308) (lf 62129722499121) (lf 1071979318672736304) (lf 77978150488493595035746308)) (node (lf 88520954929289) (lf 3490135) (lf 88520954929289) (lf 88520954929289)) (node (lf 65425170178103) (lf 7822176175558769311768) (lf 65425170178103) (lf 65425170178103)) (node (lf 729111) (lf 9371765743541136310324) (lf 729111) (lf 729111))) (node (node (lf 79791760605869319544422404) (lf 17114783927) (lf 7674701293364533772296) (lf 79791760605869319544422404)) (node (lf 10773348927599102173218) (lf 13087408144) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953575585) (lf 1144006672784883740) (lf 12953575585) (lf 12953575585)) (node (lf 1663131) (lf 131955220676686) (lf 1663131) (lf 1663131))) (node (node (lf 43431850270731) (lf 3449251) (lf 1062946279820984368) (lf 43431850270731)) (node (lf 792726454291169416) (lf 12885450816) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502109321) (lf 819749700785061918) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726437) (lf 122604673761288) (lf 7315726437) (lf 7315726437))) (node (node (lf 1204243) (lf 3244337) (lf 1062963868517138488) (lf 1204243)) (node (lf 11216124835161333628944) (lf 9297915697060171284496) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750412365) (lf 139649252048936) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 116012436684880) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 872488965) (lf 16175177937) (lf 134155384815672) (lf 872488965)) (node (lf 10671579275) (lf 3342691) (lf 10671579275) (lf 10671579275)) (node (lf 1107986125593821334) (lf 7600869289869380583448) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023635) (lf 8855337974269622157364) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 16980599019) (lf 936825693676175372) (lf 110512261243017)) (node (lf 1368103) (lf 1597468) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 12214255644) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980386013) (lf 8855337980866691924032) (lf 16980386013) (lf 16980386013))) (node (node (lf 10671497359) (lf 3326223) (lf 1062977066146562152) (lf 10671497359)) (node (lf 130304007577771) (lf 15033983072) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 7822239229252087496734) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 950352989259120652) (lf 15906676901) (lf 15906676901))) (node (node (lf 46730922074117) (lf 3195197) (lf 46730922074117) (lf 46730922074117)) (node (lf 106114751733905) (lf 100065222246416) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750363153) (lf 8855364989270316662824) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639757) (lf 1004417077119418404) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 13221601413) (lf 68727329169461) (lf 1099008066416705644) (lf 13221601413)) (node (lf 105014166282395) (lf 3441009) (lf 105014166282395) (lf 105014166282395)) (node (lf 11511056563710483300376) (lf 138548666662936) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272277) (lf 9298023804341949300790) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476770955) (lf 14093884496544902398014) (lf 87970862792724) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 10603749406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 954868679756480540) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 7600977402648716738632) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 44533509398543) (lf 3522841) (lf 9002866882067200196644) (lf 44533509398543)) (node (lf 11879669903) (lf 1080971125838446656) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947084) (lf 9371900839435329765406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 1004396184921784334) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087250813074) (lf 3178821) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1089970077883973778) (lf 8855337954478412857360) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132505178579089) (lf 918834391085056054) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298226494919463764140) (lf 1099000915765919782) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 13355835527) (lf 139104664461525) (lf 7674584199774221926408) (lf 13355835527)) (node (lf 123708011454609) (lf 3506557) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575607) (lf 9298239960631389061144) (lf 12953575607) (lf 12953575607)) (node (lf 1007691) (lf 139650862661696) (lf 1007691) (lf 1007691))) (node (node (lf 9887797112474035109892) (lf 16980517057) (lf 801730904363253796) (lf 9887797112474035109892)) (node (lf 57728185999397) (lf 1409091) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 954876376337989660) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 8855446074954330406990) (lf 1925349) (lf 1925349))) (node (node (lf 114909770817679) (lf 3162407) (lf 7674647272159237783600) (lf 114909770817679)) (node (lf 16040386703) (lf 900799095143366672) (lf 16040386703) (lf 16040386703)) (node (lf 61028197556295) (lf 8264952085320225423400) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175145161) (lf 1004407180440879124) (lf 16175145161) (lf 16175145161))) (node (node (lf 12282175639) (lf 3375437) (lf 12282175639) (lf 12282175639)) (node (lf 7852171301) (lf 927825091356753944) (lf 7852171301) (lf 7852171301)) (node (lf 1990867) (lf 927851485944463432) (lf 1990867) (lf 1990867)) (node (lf 16175194319) (lf 1062972119015325738) (lf 16175194319) (lf 16175194319))))) (node (node (node (node (lf 1335429) (lf 13577312605488510795824) (lf 1004410480989077554) (lf 1335429)) (node (lf 7969714099905612644488) (lf 3375457) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93694038668630720082395158) (lf 810742501127651352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778311) (lf 113261777895476) (lf 778311) (lf 778311))) (node (node (lf 92919001325703) (lf 2007273) (lf 8707800026287440527368) (lf 92919001325703)) (node (lf 99517413531813) (lf 10939990040) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 112161729380380) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 131955623329876) (lf 6510321749) (lf 6510321749))) (node (node (lf 43432789794827) (lf 3211529) (lf 104464342564920) (lf 43432789794827)) (node (lf 1044931881915941000) (lf 13423370312) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769540) (lf 954857689606422558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 936823495659749384) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3227955) (lf 8560226103384309628990) (lf 10134659219)) (node (lf 16174686381) (lf 864785696119324688) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 8265006128515753967656) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722712141) (lf 129757338665068) (lf 62129722712141) (lf 62129722712141)))) (node (node (node (lf 1409392645) (lf 16174948529) (lf 1044957721847988286) (lf 1409392645)) (node (lf 1946378253) (lf 3260777) (lf 1946378253) (lf 1946378253)) (node (lf 31339772813337) (lf 100065759117336) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826967) (lf 8855392017465150701620) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793297612932) (lf 2072701) (lf 7674728317161321299980) (lf 7379454317793297612932)) (node (lf 10847144904496058220550) (lf 116561319460892) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115943859833552900) (lf 1144014369366392860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135030266232471756) (lf 9298077853035035983936) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 113810124955787) (lf 3457297) (lf 8560036937906308562980) (lf 113810124955787)) (node (lf 97318390243469) (lf 16107724912) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 112160789856286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9003074085041038983332) (lf 950363984375562252) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83417800140907063963435012) (lf 3326269) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 109960827043856) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 9298167911833444024360) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057823917) (lf 1099000915631702052) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 7231862348606289805445) (lf 13724936101521842143284) (lf 7674485120582419595272) (lf 7231862348606289805445)) (node (lf 8191210140627843104918) (lf 3178869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389042205) (lf 9298023787849274884120) (lf 8389042205) (lf 8389042205)) (node (lf 15101272265) (lf 9371900852629469298742) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476885643) (lf 17114816751) (lf 738671706507608084) (lf 11476885643)) (node (lf 22542605918217) (lf 1080971123556745246) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181895) (lf 1144019866924613660) (lf 5302181895) (lf 5302181895)) (node (lf 15101206689) (lf 8265069196502723313736) (lf 15101206689) (lf 15101206689))) (node (node (lf 44533509398537) (lf 3359007) (lf 8781713118765142343716) (lf 44533509398537)) (node (lf 16040468647) (lf 1008922877850550356) (lf 16040468647) (lf 16040468647)) (node (lf 114912724033677) (lf 11544100904) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 1004417075643023374) (lf 1908841) (lf 1908841))) (node (node (lf 1677910035) (lf 3293509) (lf 1677910035) (lf 1677910035)) (node (lf 31339638579237) (lf 8265069165716397735952) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 1144014372453990454) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856929871) (lf 1004400584847409194) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 1122313) (lf 9298262528114529304756) (lf 747672308692598792) (lf 1122313)) (node (lf 1008911880453079184) (lf 3441023) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12819292319) (lf 94568603435036) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 123158724870216) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 1144052859925168320) (lf 1098968479770247204) (lf 95117487743109)) (node (lf 57727649128457) (lf 139649520484419) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 1144030862041055260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 9372026969911710318676) (lf 1925351) (lf 1925351))) (node (node (lf 97317584773261) (lf 3309863) (lf 1071953475719856176) (lf 97317584773261)) (node (lf 1071953479747289230) (lf 1080943082922541072) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465358) (lf 7084369471799921393704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 1071979316793688084) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3359055) (lf 12282224791) (lf 12282224791)) (node (lf 134702322573461) (lf 1143997876691763224) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1008919577772163150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 1099000916034355242) (lf 16040911055) (lf 16040911055))))) (node (node (node (node (lf 1597575) (lf 16175194349) (lf 122608700391480) (lf 1597575)) (node (lf 972865490711117960) (lf 3490145) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642841255) (lf 1008900884732313624) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 138550545711156) (lf 974871) (lf 974871))) (node (node (lf 92918464454789) (lf 135256306680024) (lf 8781289767206029213708) (lf 92918464454789)) (node (lf 125906229469349) (lf 900827138058944536) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 138550008840220) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 138553498501216) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961593097067841052682) (lf 3195149) (lf 936853186835775550) (lf 9961593097067841052682)) (node (lf 1342130965958639626) (lf 13826023502) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443769480) (lf 1144008873956327454) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 1062972116733624328) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3424567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 954857688666898448) (lf 12953460881) (lf 12953460881)) (node (lf 62127843434513) (lf 7600959370658021179432) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727060930637) (lf 950352990869733412) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 4630683653) (lf 16577896691) (lf 1062972120760156228) (lf 4630683653)) (node (lf 34636696838159) (lf 3195245) (lf 34636696838159) (lf 34636696838159)) (node (lf 35737953542185) (lf 9371765728147973521432) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002143725928598) (lf 112162400469046) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 1006739467) (lf 8389566557) (lf 792711603501269006) (lf 1006739467)) (node (lf 11342766215) (lf 139651063988252) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 13825064988) (lf 125908377215173) (lf 125908377215173)) (node (lf 778271) (lf 9298086860234290741312) (lf 778271) (lf 778271))) (node (node (lf 13892706439) (lf 3178773) (lf 8560081973902582349860) (lf 13892706439)) (node (lf 792728653582860428) (lf 16913031292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162629) (lf 131951999451166) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 1044957718492545036) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920812058490978322) (lf 123154966773776) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132505178595529) (lf 864790096044884020) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590605) (lf 122606687027238) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1543626759) (lf 139104664576181) (lf 792721504474628104) (lf 1543626759)) (node (lf 88521357598865) (lf 3342709) (lf 88521357598865) (lf 88521357598865)) (node (lf 1423205656265392156) (lf 7822347312344609701912) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 14564270233) (lf 9372080996614564446262) (lf 14564270233) (lf 14564270233))) (node (node (lf 15944059559947) (lf 2089213) (lf 7674638249566820237332) (lf 15944059559947)) (node (lf 57727649128487) (lf 1144021518340046878) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 1080973869248479260) (lf 13490512007) (lf 13490512007)) (node (lf 942181) (lf 9372081006510169096264) (lf 942181) (lf 942181))) (node (node (lf 10035389090457605734408) (lf 3490079) (lf 936839987327336486) (lf 10035389090457605734408)) (node (lf 12819194023) (lf 1135030264486920288) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132676) (lf 1080958479844114472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040680) (lf 122606285127700) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2080563219) (lf 3408201) (lf 2080563219) (lf 2080563219)) (node (lf 7852171315) (lf 756688302966538264) (lf 7852171315) (lf 7852171315)) (node (lf 8855446076609906966672) (lf 13825835086) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826438324303) (lf 1004407181917274154) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13745036271621) (lf 8523800679) (lf 792708304966385672) (lf 13745036271621)) (node (lf 352291) (lf 1597475) (lf 352291) (lf 352291)) (node (lf 1144019871287656606) (lf 810740295393411100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810587) (lf 113263388508236) (lf 1810587) (lf 1810587))) (node (node (lf 774698310208405636) (lf 3219847) (lf 1044926383753330726) (lf 774698310208405636)) (node (lf 97318121824421) (lf 13087703092) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 1135039055815114780) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 1004380791356112904) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559497) (lf 3162411) (lf 8560226095687728234544) (lf 114910844559497)) (node (lf 35737416572945) (lf 86871082516496) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967695) (lf 105564391079976) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960523) (lf 116009886548010) (lf 7449960523) (lf 7449960523))) (node (node (lf 31337759285257) (lf 3539279) (lf 31337759285257) (lf 31337759285257)) (node (lf 134152566751380) (lf 86871619387416) (lf 134152566751380) (lf 134152566751380)) (node (lf 134704470204565) (lf 1135023665873649748) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1004407182319927344) (lf 62129856946281) (lf 62129856946281)))))) (node (node (node (node (node (lf 90119) (lf 62129856716849) (lf 1044951123838697520) (lf 90119)) (node (lf 10330573028832560988168) (lf 3490133) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772796967) (lf 92369177608216) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 100067638165556) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 40134926082057) (lf 2023655) (lf 936823494652919816) (lf 40134926082057)) (node (lf 1466531) (lf 9663963152) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 927833887449874460) (lf 4362543153) (lf 4362543153)) (node (lf 2056403) (lf 139651667968076) (lf 2056403) (lf 2056403))) (node (node (lf 918828891648401540) (lf 3293443) (lf 882802294725836848) (lf 918828891648401540)) (node (lf 97318121808009) (lf 13087719478) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 7600815249972386922526) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 1004396184519131144) (lf 1597603) (lf 1597603))) (node (node (lf 7674638256168252850316) (lf 3326251) (lf 936856480001851448) (lf 7674638256168252850316)) (node (lf 1369155863667154984) (lf 7822176171160722800656) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092016033906830) (lf 123156577386536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 104464342736958) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1597587) (lf 16175177961) (lf 129757338239032) (lf 1597587)) (node (lf 2080595987) (lf 3228003) (lf 2080595987) (lf 2080595987)) (node (lf 855784546461073558) (lf 98966247473176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023641) (lf 7822284277342989189172) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 8523833451) (lf 936836692819181580) (lf 92919001391241)) (node (lf 8412490009117514285188) (lf 286748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 927840484519739420) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389369885) (lf 7600959383852160712768) (lf 8389369885) (lf 8389369885))) (node (node (lf 87420906365063) (lf 3211535) (lf 1044949473497514064) (lf 87420906365063)) (node (lf 1053936882281627786) (lf 15033172003) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302214667) (lf 9297969747952281223198) (lf 5302214667) (lf 5302214667)) (node (lf 15638241445) (lf 122606285062156) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496389) (lf 3277113) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751766673) (lf 6715425569931664982032) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 9298077839840896450600) (lf 53331750395921) (lf 53331750395921)) (node (lf 13429788193594314358860) (lf 1004407181514620964) (lf 13429788193594314358860) (lf 13429788193594314358860)))) (node (node (node (lf 13221568645) (lf 2007157) (lf 1071984269629177960) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 3285391) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511056563710617616424) (lf 116558433779736) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288969) (lf 138550679928886) (lf 6510288969) (lf 6510288969))) (node (node (lf 5033287691) (lf 69827243663423) (lf 738678309751390228) (lf 5033287691)) (node (lf 15503646887) (lf 810734798842003486) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 17046683676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 8855446067257749012544) (lf 1843297) (lf 1843297))) (node (node (lf 26939175854093) (lf 3408153) (lf 1044925280483213348) (lf 26939175854093)) (node (lf 1062946280693858444) (lf 900827140743299136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 9298086841542593069086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 1004392886386851854) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 3506497) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 7527172381168909221904) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132505178579145) (lf 1135006073687605300) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167084) (lf 1044957720237375526) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 11208302727) (lf 16443547861) (lf 6493992579054663139336) (lf 11208302727)) (node (lf 106113677861009) (lf 3375485) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823216672799) (lf 8855446045267516456984) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 123158187999296) (lf 680011) (lf 680011))) (node (node (lf 9887580933094851559428) (lf 2072817) (lf 8781587009179482718228) (lf 9887580933094851559428)) (node (lf 26940786647049) (lf 98967590559796) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1008918473160097820) (lf 57729259987013) (lf 57729259987013)) (node (lf 942187) (lf 9372081008709192351820) (lf 942187) (lf 942187))) (node (node (lf 97316511015049) (lf 3260709) (lf 9002893906963499352106) (lf 97316511015049)) (node (lf 16040419471) (lf 756683904920027152) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898083468) (lf 7379508369780556333096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145189) (lf 1004399483859370004) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268893331) (lf 3162443) (lf 10268893331) (lf 10268893331)) (node (lf 31339638464533) (lf 864774695634042904) (lf 31339638464533) (lf 31339638464533)) (node (lf 679955) (lf 17047060606) (lf 679955) (lf 679955)) (node (lf 132507192090831) (lf 1044951123436044330) (lf 132507192090831) (lf 132507192090831))))) (node (node (node (node (lf 1106053) (lf 62129454063665) (lf 1099000916437008432) (lf 1106053)) (node (lf 88520954912905) (lf 3359067) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772698647) (lf 8264898033328603856920) (lf 31339772698647) (lf 31339772698647)) (node (lf 680007) (lf 105565196386356) (lf 680007) (lf 680007))) (node (node (lf 84122371432583) (lf 16577781943) (lf 8560145008904202862600) (lf 84122371432583)) (node (lf 10773348921001831055364) (lf 1134996725959720976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953460897) (lf 98967589650460) (lf 12953460897) (lf 12953460897)) (node (lf 2056347) (lf 138552290541646) (lf 2056347) (lf 2056347))) (node (node (lf 17043571204103) (lf 3547567) (lf 1098975076840013872) (lf 17043571204103)) (node (lf 1044931881915957412) (lf 13087801408) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595131529) (lf 11544018974) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 1004407179635572744) (lf 7852597349) (lf 7852597349))) (node (node (lf 3422724115) (lf 3309873) (lf 1071971067906097208) (lf 3422724115)) (node (lf 11879686313) (lf 810742500590780432) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 7379562412976084877352) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 122609506451536) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1409359877) (lf 16175177905) (lf 1004410481794383934) (lf 1409359877)) (node (lf 86871821664394) (lf 3178857) (lf 86871821664394) (lf 86871821664394)) (node (lf 1107989974220062870) (lf 7822230218754297856024) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728663) (lf 9298059832039456702516) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 17114816755) (lf 1062926485121597452) (lf 6198790635083801870468)) (node (lf 56628540137479) (lf 109964249595932) (lf 56628540137479) (lf 56628540137479)) (node (lf 97926681115943860034904130) (lf 900819985864507420) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832804045) (lf 9371846814931498893376) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124972175) (lf 3375377) (lf 6494001601647080685604) (lf 113810124972175)) (node (lf 95119232770189) (lf 16107044899) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 9297978755151535980574) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 1004396184787566604) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3244349) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030800529) (lf 8264961079325340647440) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843385361) (lf 9298086847040151207976) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639725) (lf 1044957720103157796) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 11074183301) (lf 13724936101522781798452) (lf 720652915320127496) (lf 11074183301)) (node (lf 88521357582479) (lf 3457393) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 139648178307096) (lf 4362510365) (lf 4362510365)) (node (lf 14564368585) (lf 9298077847537477845046) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624254603) (lf 14093884496544365527102) (lf 936836693356052500) (lf 13624254603)) (node (lf 1384489) (lf 13087522846) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 1008911876090232860) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348688) (lf 8265060189303468556360) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 26939175837705) (lf 3375389) (lf 8560226089090658467876) (lf 26939175837705)) (node (lf 16040468651) (lf 1144021520621748288) (lf 16040468651) (lf 16040468651)) (node (lf 100344827939109294114897932) (lf 9298167906335885885470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 1004399483456716814) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087049461892) (lf 3195205) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1089971177395601554) (lf 7600977371862391160848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353737) (lf 1008906383632629814) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007367613317292) (lf 950356289807319082) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 11208417415) (lf 139104664461493) (lf 8560027915313891016712) (lf 11208417415)) (node (lf 864779649745617040) (lf 3359103) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691372703) (lf 9372026936926361485336) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 112163608428616) (lf 614427) (lf 614427))) (node (node (lf 95117487743115) (lf 1974497) (lf 90170691354660) (lf 95117487743115)) (node (lf 57727112224777) (lf 1597612) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 1008919572671741980) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 8855446078252865290324) (lf 1990885) (lf 1990885))) (node (node (lf 88520417976457) (lf 3211559) (lf 855780690384846896) (lf 88520417976457)) (node (lf 16040583311) (lf 918813493921284112) (lf 16040583311) (lf 16040583311)) (node (lf 61028197556239) (lf 8855247895680004816936) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175145129) (lf 1004410478975811604) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671546515) (lf 3391821) (lf 10671546515) (lf 10671546515)) (node (lf 7852171285) (lf 954846689523630104) (lf 7852171285) (lf 7852171285)) (node (lf 1728659) (lf 1008916279237279816) (lf 1728659) (lf 1728659)) (node (lf 17114718443) (lf 1071972721200316458) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 1597573) (lf 13577312605488242360368) (lf 1044957721042681906) (lf 1597573)) (node (lf 972865490711134356) (lf 3408225) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 93696104730989123407855654) (lf 11543969816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778263) (lf 116560312827956) (lf 778263) (lf 778263))) (node (node (lf 110511187370119) (lf 2007257) (lf 8781587002582412951560) (lf 110511187370119)) (node (lf 95119098552453) (lf 10201096216) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 113261241024540) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 138552693194836) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789794823) (lf 3227913) (lf 114359947362360) (lf 43432789794823)) (node (lf 1400875) (lf 13690830883) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1008900885134966814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 1004417075240370184) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403094675) (lf 3277107) (lf 8707800059272789360708) (lf 10403094675)) (node (lf 12953460905) (lf 900814493138354192) (lf 12953460905) (lf 12953460905)) (node (lf 44535523123217) (lf 8855301938875533361192) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792478797) (lf 130856850292846) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 2483134469) (lf 8892402629997261095088) (lf 1062972120357503038) (lf 2483134469)) (node (lf 1946329101) (lf 3309929) (lf 1946329101) (lf 1946329101)) (node (lf 35737953558569) (lf 7822239225953552613400) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 9371954894725486215220) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399558) (lf 8389615733) (lf 8781587004781436207116) (lf 7379454317793767399558)) (node (lf 88859811120682653817520134) (lf 123158389325852) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 12885426204) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 9371864829330008408128) (lf 794719) (lf 794719))) (node (node (lf 13892706443) (lf 3522833) (lf 765702100364902436) (lf 13892706443)) (node (lf 130304007577765) (lf 16912449571) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 113260301500446) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1004407179904008204) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 3162431) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11289650596080848748562) (lf 112159850332176) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 132505178595533) (lf 9298239969427482083368) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104396091597) (lf 950352991003951142) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 1105927) (lf 16980549875) (lf 720657313366704136) (lf 1105927)) (node (lf 8191210140627843104910) (lf 3195253) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 173727132581916) (lf 8265042148516679974936) (lf 173727132581916) (lf 173727132581916)) (node (lf 1843417) (lf 9298167919530025418806) (lf 1843417) (lf 1843417))) (node (node (lf 13624500363) (lf 17114783935) (lf 7674584206371291693076) (lf 13624500363)) (node (lf 57727112241189) (lf 1134993975837745182) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 927851479636181020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8302034753247350751392) (lf 8855365006862502707272) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10035389073414974177288) (lf 3408159) (lf 792724797640802342) (lf 10035389073414974177288)) (node (lf 12819243151) (lf 1144030866671910996) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323533) (lf 864785697729937448) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243913) (lf 1044957718626762766) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2080579607) (lf 3342661) (lf 2080579607) (lf 2080579607)) (node (lf 64325255864371) (lf 8855364976076177129488) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855446076609906966728) (lf 12886310976) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826572574823) (lf 116009885696042) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 13745036271623) (lf 2023543) (lf 7674593206973476683784) (lf 13745036271623)) (node (lf 1008911880453030032) (lf 3473791) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325175) (lf 819741997224149020) (lf 17114325175) (lf 17114325175)) (node (lf 1810643) (lf 131954818023496) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787525) (lf 3162371) (lf 792724804620124198) (lf 112709673787525)) (node (lf 57728185999369) (lf 12080021539) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 1080987063388209180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 9372081028500401651824) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817677) (lf 3424553) (lf 1098975073886732336) (lf 114909770817677)) (node (lf 1071961176731369614) (lf 1134986279256293392) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929432590) (lf 8264961092519480180776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 1099000914557960212) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3408207) (lf 12282159239) (lf 12282159239)) (node (lf 134702322458773) (lf 774706007527112728) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 1135020367338766414) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718415) (lf 1004400585250062384) (lf 17114718415) (lf 17114718415))))) (node (node (node (node (lf 1204363) (lf 132507192107217) (lf 116012436029496) (lf 1204363)) (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1080958478770372632) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 139650057355316) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110510650499205) (lf 2056315) (lf 7674512144379207122956) (lf 110510650499205)) (node (lf 99517413499013) (lf 1080971123154092056) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 139649520484380) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 139653010145376) (lf 8389369941) (lf 8389369941))) (node (node (lf 9961593097067773902854) (lf 3244301) (lf 1044939577892864062) (lf 9961593097067773902854)) (node (lf 1342130965958639626) (lf 14227767331) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443753096) (lf 6715425577628246376478) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 1071979315988381704) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3506487) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1008900884195442704) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395977) (lf 8265042157312772997160) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429645) (lf 1004396186398179364) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 4630814725) (lf 16443662515) (lf 1099000917779185732) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 3244397) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35737953542169) (lf 105563317338136) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 113261912113206) (lf 1777753) (lf 1777753))) (node (node (lf 2885787659) (lf 14020088513050675347548) (lf 936826793187803150) (lf 2885787659)) (node (lf 15503532199) (lf 756691601501478942) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 14227767324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 9371873836529263165504) (lf 1843423) (lf 1843423))) (node (node (lf 13892837519) (lf 3195157) (lf 801730897383931940) (lf 13892837519)) (node (lf 1062946280693907620) (lf 17046683683) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 138549069316126) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1062972117002059788) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283283) (lf 3375425) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617462112403) (lf 131951059927056) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858284177) (lf 900818893063913524) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127590573) (lf 1004407181648838694) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 2617368583) (lf 134706483601589) (lf 87970057486344) (lf 2617368583)) (node (lf 106113677910169) (lf 3252619) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 9298086838244058185752) (lf 1564735) (lf 1564735)) (node (lf 1777817) (lf 109964048269376) (lf 1777817) (lf 1777817))) (node (node (lf 42333143932939) (lf 17114833137) (lf 801722101290909716) (lf 42333143932939)) (node (lf 31338833174537) (lf 810740302842593320) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 1135017065582231580) (lf 15503843527) (lf 15503843527)) (node (lf 827427) (lf 8265069198701746569292) (lf 827427) (lf 827427))) (node (node (lf 79724190736521) (lf 3522847) (lf 1044926379994841126) (lf 79724190736521)) (node (lf 11476983951) (lf 1144052856904466556) (lf 11476983951) (lf 11476983951)) (node (lf 8117504253868195217548) (lf 1135001675372658728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807456308923179341512744) (lf 1004392886789505044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3691175955) (lf 3424585) (lf 3691175955) (lf 3691175955)) (node (lf 64324987412517) (lf 94568200765464) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609906933904) (lf 14228488276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 69826438291535) (lf 950367284923760682) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 22541666164741) (lf 8523800631) (lf 7674638242969750470664) (lf 22541666164741)) (node (lf 417827) (lf 107212047613968) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 819747494782369820) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 116561923440716) (lf 1827019) (lf 1827019))) (node (node (lf 918813498284261508) (lf 3227907) (lf 792727003643379754) (lf 918813498284261508)) (node (lf 92919941079177) (lf 878307492533633076) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1144046255204073500) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 1004384089891045384) (lf 1925315) (lf 1925315))) (node (node (lf 114910844690577) (lf 3195179) (lf 9002947953457562779696) (lf 114910844690577)) (node (lf 62126769446953) (lf 9297870661063897497616) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 109962437656616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960491) (lf 122606956314666) (lf 7449960491) (lf 7449960491))) (node (node (lf 48932092846101) (lf 3375445) (lf 48932092846101) (lf 48932092846101)) (node (lf 1098977826827436180) (lf 8855148807692109463576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406084) (lf 1080987067414872160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 950367285326413872) (lf 62129856946257) (lf 62129856946257)))))))
set_option maxRecDepth 524288 in
private def p44548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132249fc5f10be642443e7c49b00a61ccc26440098e1e159c82d8a2f146223e447e896d127e26b451e8a5710aa213c2f885f30dce424424d80530e66132c29b80090f4a4252004c55920a208dc22e8237006a421c170873b04f610e40da8009056906e683b827b0ace416c3e782cf0612424c387873b037217c42f990910936014c39984c909ca1d849118a2e837341dc3e7830921261cec843870f059e211c2b3905b1e264894848849b00a61ccc0dc876109ca1324263851f8d5e194430141b98e1e09ec5178a31146a23e447e890512da24fc52b89a70a3e21542238001037148963e7830921261cec843870f059e09ec2b3905b007a48943fd875d145e28c451a88f911fa24144b6893f14ae269c28f8855088e06e60048453037148962b3905b007a1f3c18490930e760c7c167827b24464892915c6510c09489624a870f139a28bc52a84b50eba215429b879d116a48b23e7c56720b60c7c84392092122125438d803d0be61f3c849873b05c2489442a88b5245625b447c89cd145e12d43ae85370ff61e74916c7cb212948ae84382e10e76489e13d82b2a44b0b8439d827b14aa488e47c896d05651f3e2b3905b063e4824848871b2446420c1408727054e0a94008804b20a208dc9128c95244e48ac83d88b5017e1f3c29b921c992b414482d8237192a4242915c31f241242442b3905b0be61c9c911908305020a94153804b20a208dc91280110e3609ec913907b017e487429b87c90eea215418e8a552453298c4be52278f0e0c9a912d051212220ac64ad0950ac2151464a522384f6159c82d831f210e063c41d84070776264447c8a5524464824848871b0be62142911d087080e09ec41d856720b6063c1dd899311fa25bc167830921261cec1594567863e421c140804f0ace425439682a705560b3c17e830907a20fc41fb90772126420c84c827b0e76101c41d82b30772484e4b78dc794ca264a2b3c04f063e421c140856707a20fc41fb9083213222ec13f883b0e2a371c15387272126213c52a88f912da2644909907707721014910c3512119487e13f800900ae0eec20182cca42709fc1708407243d371e41d827f2442421a2b3c56720a2013c18f828105560a8c3998793073203f4083801f019e073c357855c8acf159c6e3907b009e0c7c84383d107e20fdc8419099117609fc41d871524264824910c2cf05fa0c2483b9093080e213c52a88f912da264490fc51f242f00241dd5213a106036c3c9831f210e0a0484885610a8a484c15382fd061241dc2038dcd111210b4314889ca4270c7c8438727053a424c6ac82e1069241da6e3c0bf243e159e06d804f063e421c14082ab0e661cc484890990a8a371a2b0c5670cf215826e3c79311760f946e38dc10d66159a18fc281066e0cd4194909520a241ec909921721221ccc18f838f0551483e2978562863f485c8488733066e425419a9051065241ec90980bf0ef20f4490f905b063e420c1f990990e2a426445d905b017e1de413e920f2441248e5098922a44300d411b849b123629540768537099617c442a431f806a08dc24d80bf04fa063c18f897d11f2246c49e80ed037214dc2f884caa43f0f443bc827d07e20fdc84190990e2a22ec41d831f12fa23e452a884ea42f0cd4828832920f602fc19b90950ef209f438b85450072485c18f897d11f2246c51d80ed0f4a08dc45d905b07ee426290ec039092a0fc41f9905b213208dc2f980ed096a486e48f921994be274290bc33520a20cdc84a85450e2e0ca483d9213017e1de413e8281071e0aa4398909911761e9490ad20f1475484e05f877904fa00ac029804f2122416c2a2823701da484648d920f91f225f418f520d907e0f32905c23701d9482614080530e660a9a903ca5f12c91e3e38c803b0525035e3c780d7064d289e4808a270dd148161e383c900261bbc15552038e721d725ccd05106f641540c2814717314806354864d0dad1f2e3e586ed0f9d47fe13e805f056947f649791fb94e225528fcd06d23ef0fac82d4bc9979247e48fb85a10b162f5a5e4d1fb23ee2f342c78bc8a3f747ec76885911dad47ee2d4859d1d9947e62d785a30b2e3b828fbcbcf17a616545e351f580b61cec15a49e194a227828f9c6bf0bd2193431e51f185ba0b4483751ef8d7e16d42958580a3db1b048e5450b8a1613f431e51eba0023ffc31e4f359e6a3cdc31e51e98f7a096c8f3c22d0051147e39d82b68a33147c31285188f17126c2fe872f09951e263c587890d21479632e8218a3c7197410d51e1942e477e5358a00a3bb1a842fb8239140629844a951db8d3608e436591d992a2475e5358a16a3ab148c2a451d38a66161a8e8c1c50431185e30e86171199473e36084d90a5616cc2c051cd8d7e16ec8e5c4d90b09472626c86bf0b7616028e3c52b0ab94716839907d05c242028e1c95514e225128e0c65f043546fe466821d92ba287c53c4213843a18a410947e18e721dfc3f047bd83de08ac12d47ad8f5a1ef438451bd870616a40718158a3771af411091b4a3731ebc3df8708a36f12542d585a5096146d623091b0a3671adc32086950d9946c60f18240a35f1a5c2d38548a35b425c84a880120fd46ae35b85b10c921b428d4c6970d6e169c8d3c6490d91469606580cf0d21468e13e831aa34306641e5519f84f20a3a8cec04901fd) (q (ReplayFast.packedGroup 6 0x296c91b800920fe121c0dc9099212a22ec38a922120a2244427e908307e2416c11b845d135e26c4480890514b229043d286e7109d13f652d800920fe121c0dc9099212a22ec64a8d5d0e2a24441da883b09fa28fc4808a59109d13f624d81b92132425445d8715001241fc1408f131e2e1e943d387750ff6202c8d690930e8a1c243b9888309fa211434588af0ff20d9c2c04a5b801241fc24381b92132425445d8c951aba1c54910905112220a0484884950072151491f905b009e0aa41f890831076491c25884e514b6241452087a70ff6202c8d6909324931d143b94a5ba122488482890950372426438a800920fe121c45d8c951aba244491f905b0502013c15483f1210620ec52d52478372426484a88bb0e2a24444e9890514b7296c427524593a649065238a5aa47f151401c849511761c5411b85f308ba12d490c89ae992b48849048d57009e32525ccc1b92132425438a922100120c5c1a1920917314886004907f090e06e484c89110096355c197833b20f6425413e88bb242b1f94273c4e708b135c64808a5910a9357e3d08387248628f26aed0951222002483f87270542424c40582f31ade35944768d709aaf002483f84870372426414082a70e4e1cb4849909510160bcc45d8d5d1aae23b46af4d59a456356a5ccd09120a241fc84a85610a8a25046ac8b99235a0b641b6907692831de413e9214837348fc004924106620cbc9109051248a2444004907f07ee0fcc82d9087210608dc01a848704fe063c22b89ab135a26bc47c88fd120226444c5894103720e1c21d81b4a48b414484a8911246e42442b085451c25490e532898aa4831cc4488800920fe0a0415282a707ee0fcc015804b20b6421c8419051046e121c13f818f08ae26ac4d788f9120226444a081b9036a10ec6aa523f8e622444004907f050241ec13e923f054a0a9c1fb804b20b6421c82884870a3d48fe83d827d0e622444004907f050248fc84a92210ef20d0c02587e5055225f44c083f707e623e4480905b210e420c4c48a3b132a063c243838b03720ef41c381430806101c36e82f320ee1e8c84985370e9603fc00c82cca47f0cec828907b04fa2444004907f24820fdc91f52418676414483d827d0e622444004907f05020aa4027923fa0b6147c2439086a42b02fc2a29214a40b0a049025215a42a1e8a91ed09724770dbc82a4a439216290a91cca6312d948de14080530e660aa291ac715092a00e42a284b5109a1e92910d095244241fa488c911210648ce1e99086a46324044b8522fa45a1de44c38a2d8dd2242c516522d8ef20c6a912c7c524471e0c3c28690a443202c90ec89521252446488905b03320f44140920d213248461f290869bfb25b4531898885971c2401482cb0e1200a444789f983ee10ba49fc2810e6220fc1558013079524461f190868fcb159c18d90510ef20cec84a4567817e0c62004d0870ace416c1f180088a8725bc18fca6512fd0026004922100120c7c13e8542863f159c82d831f00120bf490490910fca42642f9871b0502244400880bb054e1cb484a834920f61de4190897d11f2295445d88549223159c18f800905fa482484887e521320a04488804b054e1cb484a905b0be61c6c01e84951176215452d890513a612d4830853702ea03fa488c56720b60024843905109020d2428f907a8fcb002417e856720b60c7c84382810e620a9c152804b07e641448418237031e101424083b70fca26422a1c34920f506e60c783b6801341dc0dc908d0a8641ec8438481081209ec2b3905b0012414411b834f069a425c82a873f00be0ae44b687e591f226ac22b4411920a265a004d077063e421c0dc908d0812002484c873104f6159c82d82810821150e18f90870372423424090770812002484c873104f6159c82d82810a3e4144208c04b054e0aac167830907e6424c841873b031e104228fc237017e115c18c84e7a45226aa0dcd07704f6159c82d831f210e06e484a834b20f6139c015804b00a641448488561046e02fc38b85451b82487407690831236063c20388f913220eda273c00921321cc483b827b0ace416c18f908705020a9c15582cf06120fcc84990830e76063c2038411876e264c47e896f056506e683b800921321cc413d831f210e0a0441788c10f8e1dd43c08787212e41ec39f835720aa031402f831d12fe23f44b791ff05720b3c20382a507e6420a004d07704f6159c82d831f210e0a040dc8409211a002484983090e4e4824153802b0096414464a82371056122c1d9814306960d6483d90970efe02fc90880e680130c7c8438409211a09ec39d82e1001222d445d90950e5a20bc3e387750f0e41ec1ab9055018a47fc4b788fd12fe0c72004d08705c21cec387856720b600243b084e5127e215452a88f912da421c387856720b60b8439d80090ec2139449f885514b624144e9875d0822103c20488470a3e13bc273909089df126c0298733098d139e2b3905b09ca24fc18f908705c21c3c4238f151e223c4c24a84a1007a13bc27384b50c3e28245058911121a28544fc8a7524561f9484a85430d9237f44748dfa8fcb291451187fb0e761c3c13d8f150e5a1f243ba87810f0e1ba484b907b107247fc46687e50a4615ca51ac35720a9147e2b3905b0a6e147c8488495007a12d228fc5671e26126c02987330a3e) (ReplayFast.packedGroup 6 0x22ec1e790950dfa356a52cc911001241fc064836f20a2423411b8a589ae3002483f90871742420c00882811abe06e418987270556121c54282cf07e2416c6b8907720f609f4702520380220a046af81b900120c4c39382ab20fe421c5d09083090e0fc482d8d71150a41dc83d827d059e1b84702d1ff20aa03244e84de981762a1483d8dd184fa0c626b8cba12106357c05d8011150a002483d827d03720b3c488907f050225b44b788f911fa28bc52a897f063a1b6c37387750ef2425439682ab07e20fcc843905b2132121c6ad89d11aae214a5d0c0bb150a41ec13e8ba112de23f44bf8318974302ec6b88a85174135c6542907720f609f40dc82cf12221b84371831d12fe260447e8901210e25bc4ca8de89abf2a1483b907b04fa06e416789111abe420c6b8897f130223f4480896f132a374437190871bd3101c90b82b09ba32a146af90831ae225fc47e896f174341dc83d827d03720b3c5d082b29ae32a1483d827d0fc9357e6b881b9052a007c542907720f609f416782811ba2357c1594dd1950a41ec13e8dc592de23f44bf87e49ae302ec542800920ee41ec13e81b9059e41fc37087370e7e0c7484b897d12fe23e447e9087131226e42438387070a1fec6b8909506761e04828814720aa04dc1b787f9211a2314204846a9ae306e41678a85001241ec13e80bb0dc20c7483b897f11fa25bc14a801f05021e4c1a180c920aa017c1588d5f88060f1a6acc77f212d2eae1f890831743101c8434b95891a418247bc8f700192a16004907f210e121c5d0908d1ab22e848468bab150a421c0dc82cf001241fc1408b95080e420c1f990991ae20c9c1b287750f0e42548d687151176357a6b8d08704f606e4167800920fe0334069905120aa051c1c28dfd12092e565d0908d150a002483f8d71019a034c828818520aa051c5ca846d172135c613d8ba1211a421c0dc82cf001241fc1b2836320aa24144b688f913120e1c6e291ac9743421c0dc82cf240623e44b68ba11ad641da5d0cd7117422a140dc8dd103720c048498009249641fa6e8c2bb1ba12e860dc8301212635c45d58a85210e002483f840521060fcc84c835f1742485484a880b117637a44758e04974341440dc830121262a14004907f20aa06140a38ba124970d8440290969ae32a14004907f1ae203340699051030a41540a38b929ae3480c47c896d24962a146b8524ba10e06e416780090f0e1e3484b8837060241dc13d84090e7e0aca901c989240606e4167800920fe0334069905120aa48fe0a38384a40737144c481b917560a6c54282cf001241fc1c38385235a050c1b380fd20aa051c8284dc5950a480a5d5ca8500120a046e287270556012c5c7836706c642345d591ad0f0e48fa5c7d0511222002483f9055030a051c5c74bab837237141809077210e0b3c004907f090a2eaa6e2ca85210e06e4488800920fe424c189835d06c2423484b8485100a36f44788dc4a48f09ec20383b8950b002483f9087090e0cc40dc82cf150a0d9c1af8363235a41dc8468bab870e37f46b54a85801241fc8438487065e41440dc829506620b3c4889055030a051c5428385131223e44b6890520ee0c041b091ad106e2eaa482cd6b00be423448282b491f723ec006523f80220c9a910c27b05660ad4209805f211a0d8c82a49058e7e241290ac0cd24071e1c6b8c281064d35ae13d840905660ac439f805f212e0d9c82a4d5d8e7220143ae4d5b916a1f1c3fd881d104e425c90190929ab30d7483b4d578be217cc8488c7d8936132e2ac84ca9733125438d85f3096924f649e899194c6264252cc48308ad2536103890f921e2532482c365212d1b7e345856289fb265452f89808373421c0dc90991222002483f82811e263c5c243922120a213f448286db0dba1b7c387871b212642449049237066241ec05f831d130224044ca89d120b60fc484183b90806101c5cc907693a34144488851e920b13f40dc90991222002483f8f1314b2014c027909120b617cc6ab9093104e3c4c004907f122206e484c8a59009e416c02990910be6355c849922120a208dc24a802b120a22d427e872d090e31f416c90770e961dcc27284b313a224044d7845698fb013c0298d59053e31f26accd5b0f961abc3034d57809e014c1798d57053e35626abd22b1ad529660dc909909fa1cb49109051001241fc243891105023c4c78b8d5705520cc483d827d14b20fc4841883b0fca25f44c088f9120226244ca83b908061014203908d20ee2e6484982f3070a051c1b4905497331d2c166806f00e2226c449863c94b3488482884fd1aae0cc483d827d001241fc24389111483147c82d490589fa1cb49109051001241fc24381b9213224441408b991482355c154833107e241ec82d827d017e08dc01a845d135626bc4d888f9120224144be8a5912420c7407686e70a6e214c2f885f32122325624d84ca94834884828800920fe121c0dc90991222014c027909120b608dc2f98a40973313f439681b90502420c5cc8d57054a013c1fe4b9984fe13f4004907f090e2444198921520f5296e038863c89fb296c91b80530936002483f84870372426484a88bb192a357438a922120a224445cc907b09fa14dc26585f11ae20fc4841883b10a6296448089af08b135c62f8909911761c5482d8237148311746b889ae89fb))) (q (ReplayFast.packedGroup 6 0x26c652389b0975706641fa920c863b031418e4ba18d52180a5cac889171f196c3b8889c95ff1c6401b829312c2298c4b6800920da0d241a59077211a0b4c6b54a3392da25f45194a59801241b413c8a5895e31b8415c4a85a452258252cc91114b20c624eaca1313a9297691c89608aa315442ad869094b3031484b835b20a9290602f82b894670c6c18c86e1000e0ae247cc7fd11f1274626e8028928312542f984b2862f031418b490da0aa0314486491da12e24463bf91a2921b002418b906c89971ca4004906d005600fc01d80372122416c828849b0bfa132a485c2790e3a0fb41464901a12e23f639f877f121923e63bb87a0913302f40a380e6862f09e418c40bf817e0024836827906322584004906d006e09e44c08901132a0c5c83b889911220a2a44cc9811202265418b907712fe23f44b78961001241b401b908d07a2002483682792422426444c919f0db20acc201841321060a1c41f91a123f12266004906d11230b4c843478b8c9e18f218bc9cd12c20c5c004906d006e036c84682830f16424c3a588f9210622441e88911233e242c8488941212a247484882cf001241b441f8899105626d683f82e5210d226639084950ee622642728517096612742f891b910e9250624a800920da258401b919f059e28ec4e687791282151491a87fb0962426427287230ee5242e00483450e960a0c004906d121624761f6909892171c9424d83d1001241b441f890a92230f44004906d0e161c6438e871f212a4264848883f0936242e8dc88750bfa47da448c74b0506002483682791e263c5c149828b0e161c6438e871f059e425484c9091107e126c38487ab0ee62244285842100de0b3247cc961001241b401b827924660a4c36e88d987721f9620290868f172584004906d006e1c4c8cf82af85da421a0dcc07105990636028878a8013002483f81b9059e2a1483d827d031a0c048439093055e121c3f2897d11f226241c38385100a202c84b9095067641440a3836d20a90abe542907b055e1de484a872d0efe425c3ba86e70db6421c488800920fe121c40e87c7116a230422c9099136a213c3a0c90b14b918fe405838688bb297c51942af83720abc14e800920fe063484384870602424c542907b04fa0b3c488831b12fa23e44c489ab070e11643fd8805101622d484b90950f021f1a157c9111b75066e13e84830a3d0636542907720f609f40dc82cf1222421c0c6819b2106101c159896f11fa25fc4c992470dce0c6a0cdc1b9059e421c83b819b211a1024488800920fe1214542907b04fa063415982af12d9066e004908720fe121c0cd818d14b22a14004907720f606e4167891120fe1d0414d83f107e6416c84c863f212a1de445d890d11f226244d58385174211723a0c7411b7918fe0dc800906261c9c31f87811036066c3e388eb033606e400483130c7e206c393878112222a143a2818d20ee41ec16782811b7a2bc4384836f07824154062805f23fe23644b8847d0ff2240411d85691252047a31fc19b031a06e4004908714b22a1483b907b04fa0b3c488907f212e1dfc31f890d11f226241c28143172a36f414d83f120b603f44e8490d84fa25b44be82b510a7001c18e474188da481231fc009090e41fa0cdc18d210e2a14004907720f609f40dc82cf20fe066c84b877f0c7e0ad40038057063a25f447c8989090e2a1483d81b9052a0a5c52c800904fa0b3c488907f05020e1c8d6833b20a241842468aff00520664520463f950a41ec84b877f04fa06e4167800920fe25b44b788f911fa26244bf831d017e414419d91ad081f121c1c3419b950a41ec13e819b0fc907fe532891c833706e40c68a8520ee41ec167897f11fa25bc8ff923a831b0024843907f090e421c83b8853081242342039083081e100c0dc818d052a1cfc84b87410e8624441408f151e22418446c848d1c56234453a890d1416187c1e3863f210e06640cd905b043207fc61448538372063483b8a8520f609f41678853000e37141584853837241dc39f90970dc22a1483d827d059e0c744bf88fd12de0ac402f905506de4234542800920f609f40dc82cf0dc20c744be88f91342421c488907f090a111a372c7f10e11063683b873f212e1b840dc8009210e2a1483d827d059e244483f818d00960a6c8288b8f017e0dbc18e908d12fa121420482ae831b1b84542907b04fa0c6c004907f210e121c0c681b9059e24444be82af91f22684223418d850206e400483130e4e0aac83b873f212e1cdc37286e30dc21b648438a8520f609f4488907f080e0abc2048bab2106416c1f99099090e355c013818d07861c243c090951176356c18e897d130223e448089ab14aa23fc22e8853036200326add08d212e2a146ad907a9aaf2a1484386d90dc241dc39f90970812423483d827d1aae23e44be831d1ab7031491d4d57801241fc843828103720c4c39382ab20ee101c841848707e642645d5905b080629641678989135628bc1c28e051743050c11b80fd20a129666b886e31742420c6af8011001241dc0dc82cf20fe0a0484383130e4e0aac1f883f320b642642438de912fa23e44c489ab145e28ec52a83850286480c6b886d90e7e425c52c9055028e414408385371aae425445d87a49aaf06e416789110f02355c6ad88529c0b002483f848703720b3c488828108ba) (q (ReplayFast.packedGroup 6 0x48163588602a40704c48e749938d36264a702c12d04ed25564df89c714e2287c4aa8a1d1c0a0902900c67d0d1e230a5d0c5e9174147e64c981d7144209044afc9cb12bd47de35585cb0dad475e20c899d94c226728e1c69b0c92264c8d6c2052343286488aca611291426644388830e1123f653888fca12f08744da5095937e271c5388a1f12aa287412086650d99132e2658a6e9ad735ac4aa5093916222bc38450918e421dca841c5e9245541fe0978580a0f717a43578602a0ef17a4301506d896e17fa82dc5b90a56157a82ad115090e4412828c5210ac93c562f485fe9e27287c50e43c783320f1a788d1c3040902e60f984dd0c7902de05b800f017138ae3e888169c0b18343664de990b2219c6e2c7ef0fe61c226dec85b10d21c226b8c65f042d356635d8d589ad729c450a48fd8d7623f26afc1f504a935663668a1514e223f64aa8a6f11f9355e32f886095ff08b40908252920b19142f1890495e3287450f89c694071a545014a69914246cc4da8a59942a29065388a6e946b1aec43f84631199280e0d7890c940328548d949b58d7621fc23388cc932f11b421549938c921b324bfc4d90a3925f65358a6892e313ec4b6ca0112cb29ac4ee48d98cbe23624aeca6114052546350890d8bc619042fc91e1236524162fc820512032804535894691fb090430e88cc91b3097c0f482169123475c534486183da085a429c11302b51f9642b88610e111d4e50f895c8ea329ac4a846e792aa132e53889be890b07b4446842a87cf2554538894e87bf1afc90043d5845a0952147c03f051d0cb635784b70c010c6e045896d14c6244a15cc7530ea218f20dcc2830ea606e2159c7190f450abe1928708820f421c083908d055e41fc24183e7017e420c004906d080a0b946ab896314ca268c22342af817e420c15790991076002483683df020e423413c82b920f60acc83b83530636415406283211302297c4ca88d885670ae483d80bf21060abc84c883b001241b41ef8107211a09e420983b9132e291c4b98983065a41541ad90970efe1cfc159432d818a017c5788320857302fc84182af213220ec004906d07be041c8468279069a0d241a7905520ee425c209805f0e7e0ee490982b8855f0024836832d055e1c4c90e432d820e423405f9083001241b413c86e1063641dc209832d212e0d3c1ad907b20aa017c15c896f14ca25fc52c432d801241b413c831b20ee1b8405f9083020e4234209877f20f60d3482a805f057225bc53289930dce0f641dc431b86920d546ac907a855f041c84680bf21060abc3f2800920da09e418d9097069e0d541ad907b20ee415402f80c50642260452f897111220ac218dc6e3017e420c004906d04f21cfc83b834906a641ec82a80c50642260452f899507720f5484342af8636425419682af212d0cb6083908d017e420c004906d04f20d3c1aa835b20f641dc82a832d0826017c4c0923105710abe18d9095001241b41578a6512c625fc4c9832d20f602fc8418107211a0d2483b8413001241b41ec8279076e0014149432d84f248b2157d21d14620c6c84a87fd001241b4157875c8637132c05f9083001241b41ec8107211a09e4149896114c625b44be831b146a41ec83b834d0826290482a42b390a60ae2083c107001241b41598107001226d483642b386a2224483b4107817e420c004906d04f20acc83b835d06d60da483d909720aa0c744c08a5f12ca041a159c0bf2106002483683d9056641ec004906d1aae356c4b0905514c60dbc48042b3817e420c1b290970e7e48844b68a6312c202fc841800920da041e1ec8d56817f00248368279210e02fc83f82e5020e2584531896d090a41dc159908d065a41ec1b1890520a90cb6159908d090a41dc196810712c2298c843800920da02fc83f82e511fa356c91e42b3890a41dc083896114c625f44b69087001241b405f907f05ca09e42048d6b05660ac483d86e110a51216242908d020e2584531897d001241b413c835d06d60da46af907a890b421c05f907f090a0cb4004906d05ca0a1c13c890d20f60d7c1b090551ae2414448e9095235a1c641c38aff051935c6843800920da02fc83f82e51ae124763c380cd06660c9a486c10712c2298c4be891d06da24326b8c147020e2eae1c28affa486258a083d087001241b405f907f05ca0f846ab40bf817e0d2c83d832d020e0024836835106ae41dc6ad9054820f02fc843800920da0b4c1a890768207040c0088106946b0d2452c907a9467072c4d5c1fb08990fa632d863c87cf421c00483e120d902fe05f848f20c102fe843908d090202fc6eb400184f226844d38a63148e25b44b382b305621b640008290865b421c004906d07ce0fa482d8319213102fe843800920da09e41f080bf20f60cb4195909515fe414218cc287175502fe843800920da0f8405f907705a628cc6ad8a34817f421c004906d07c209e46b882ed21260d4c1a89055211a0314240831912fa298c4d580bf08b2414419c90951176225484c4d71a10e002483683e11aae2584531897d06aa24726afd09720aa0c763bf831c9aaf002483682791aad356e02f82791ab60ad436c86e1051a2a1418e4d5b84f225b44b78a6314ca25844bf828d0db60c72519c00920da0b4c13c908d08120f845198a6312c2355e146890b05161c6484c84cb2129) (ReplayFast.packedGroup 6 0x28464de8a48941f26f451c49d7937a275a495ca13125524665098918934f291c4d34943948e250a505ca63141514a6531852891ef298c47b4a0d94c629124dbca63136d249653189248dd328a43744a0b94461ba24f5ca2b0dd127a651286e88ce7283c33949e7942219ca30fca0b0c3d2766506861e8a53279c294493b93d214a249cc9eb0a51135e4ec84d6832724ec0c949099272064a006c9090019240e481800c91ff23fc00642b784f60ada364c6b70d914b660f182418d7a090296bc6490d971adc365506d8c9e1abc83652d583d20952468c6bb11a146d635e91b48bff1ac42ff51f78d7e47da8e5c5bd23950f5636283d4878f0a1c1e34b99807a2e6218ec27d06394836143920c927f0fcc49f51d38d82474a155c28105550aa614082a88993126c26448458bda21120cec5ef03390a9614082a4854f0a0415342a385020a8a166c28305991b5e35f86d68c0f17a430346018bd21802302c5e90c0914d624f8534898b126c26240cb81964672263c49b098d1606360858089c712742714327850a0c9a2c1c6c10b0515fe360857e8b0b1b042c245878d82161a46dc6c311b50f3614383cc879f0a1c1e743cb850e0f2a1e4c28707914b4e0f691c084b31b1412c42538d8a094a12ac6c504a9095e3628256a5531954954491d850a247206bc28501ad1ef636287bca5a3011c05752cf8cb61db444e52cd83ea11d412dc6c504b54b2e1e08708a593136c31e52c7894613da962c23f0cde15ca961c4d90b7e1472960c5230a8d4afe0ed91a78c921adc10391a1234d4af632492b923654aee2958562a573253451052b7808202ba2ffc5e910da17fa95ac1f50c794ace36084d90c794ac626685ab255f1d6c27c52ad842e086c0de925e95ff1b1457f52ab8a0a18f2954c6bf0d56171436b527d8d6e10ec93e4a4d8442425a4efc817149a277a4e5c9cb14d94a8e26791d509ee25964b289eea48701d41c0815ca46707b410c496d92da13d24c9c6b71325049e090812700511b3635b86cc95d70714932481391ba204a50ec6bd03ae09024bdc5932525204e6eb8d5512f64a8c6eb897b1aaa239c40992329293132c24448138d6e2bac6f18de7182e2bbc4a4837f0886264c50e8a1f138e294c244844f08be11942318dbb1a1e372443281f5111210bc44e82c70eaa1da4409497b92f648ce4748de092f7197c6eb88e71aaa25ec21b843d1aaa2bac6f18de715de37246dd837f111207b44329243113a377c3aa91b3143a287c52992330ed21d8c409c81324df22b445587089027204c3e887db1bba1b0426c863d0cee1a14461857f0f26162440c4813902e204c2d2879324de376a919cde32486377c8d98a1914c2277c50e8a1f14a619044328889113a1d540f68d5506fe37642d5881710321f6c3c98ddd0d8248cc46186c10d0e1a2c31e84cd09f213d404284a109462e4c6ed85b90ab948ce33b86b30c7a376c266928a92f7375c4738d551bc6379c1bf897b089e36ea4bdcaef15d621949218ddf2366287450f89c712f6122422f846508c6343c6e486c503d22224215842f113a0efc15682c50eaa0bec03a8219038248cc8f452a38ca2195c32d92a31bc14a9e4e192a594c2277a951d2a30886305a951c6b7182e37646ef80870356264c950d1a104014816325820692931adc60b8dd90886021c4c98a1914c22524100819f035648146ef51cb8fda472a537ca710d7629bc466499594be26526accd590c1a182c8df529f84ba07a4362812f0b86094c34687ed0b054a7644686c30fa211dc46d5051902215c43c99050a0ff1b1426c85bf20fd4a6e3299242a53308244ed51cb8d8a472a94bc0f70051472e09f91ca8bef178c2fb490583562412373c6bd0dcd4a560ad893393be29844995293899e13e2933c6a524cd29365308a4ca5231944902528f886e0dfc244528d85020fea945c4a309e927d61fd89f507f9241e0068a13120d4a2634d822123f31af48fc524390e2490a943c7210e114a160eb82048c0717a43588602a3631af423391b0940f178c0cf85f893eb013c15349cb943e281a49bc9cb126d082653889f4840308243068200a50729045255281a22a270a902c5e9240941b62f4906ca4ff038c2c88158865b17a41964a4f94a2293a93ec1db238517fe25e85fea40b218c902527b8df200a293cc9bf09114936322924ca48717a43589242a4e707a4362825d04a6086c10b812124e549de0228400a38b456c17b91c4a4eb1f6c40b52738376497a938c5bd23d949be35988c2a4db17a492151bf8d7646fa42fd26b07fa217c4398708a4d7071c0df8028a4d31ac4461526781c608e2925c52b0d21140e281863c88531adc34c88a12495109e213863b085146fe8df8240a4cb07b4931c653042d1b9e12086e70911357e33e86751abd498605491e2a4bf026c0478028a4bb178c25185f4933729c44cd525b899e28265388a090c3d49665788488a4af19c44da46038ca6180a92ac3d921dd27264e589c8a4a729dc4fdca5113f549463db85cd0ac5493e0418206a49b06ac10250978d7a119c84b524b919a29643665243838a180a364c6470b561b2291ec12f239d48ee3a58772a46b16b40418106a46704cc014522b8b861612910c8a11369487630d8202a42f020c1015215899a13e2909c4a32249425e45090972361484632385ad0d95)))) (q (q (ReplayFast.packedGroup 6 0x507e0e9842aa83b288449b815aa8371a5436554199ad646ca6f9c21d11a137c63aa88169a2334446e58df114d237caa0bc2c5005150564cf899d0ea6504e53a9256a8230aec187540f857a0c32a06c72928171e04384540993d6275425853a582264e942ba5353a6a6081aa03c66f0a9950160898156a743044c11f4dfb80ea07f49d092c49837501460d86491bf5501632286411839500e0409210a8031cac26353ff894606cc52253fd844246c29fdc7db114229049cf88cf0212117c12c53f9844209029fbc4e30c7904ce116813304a54fd60f1922110fe187c53a53ada75a08fa9f9c4e1027a47ba93fd27f27e320042a651d9a3b21b329f7cf130d994fb608990baa7d7032407e53e983da086a9f3c4d90afd4f969cc8a16a7c73c4c36753e1812a07ac9da53df8a4619ca9eec04d09894f6e31d8216a7b31a342b153d78e5e13229eac4cf25d54f4e34a86410b3e128c9915327a64e17e29e8c4c90e56158a9e7c133027200a29e6c5b70a564cc29e5d37d1185471e2db91c6a7931f449b753c78fda28e29e2c2bd00e54f0e6b586caa783029c10953bf814e086a9dec6250c7208629ddc87f26394ee63b58708a76f04240a48e2b0b0d4ed632f8218a7671ccc64a53b193f6286a9d7c1e904354eb630d8572a757163497553a98b92145c0c284bb01e200a29d3c7db0aee15d430d93a58cde08fa9d1c4d90bb94e8625085f6a73f290410488a10fb6232c30c8576a73b019c187539b8ea208e29ccc0e326d54e5e96e8446a72b11e412a539393f629dc468497189461a744b885f6a7231f44465538f809a131a4e5c9cb117d276635d81db10fe276453c88caa71b15c492988caa717286495284faa5f74bec2fc538988be23329c3d2a509f14e1695284f6a43b13ec27c85f324394e0e2a6866d117d4e0634f81af109a17e29bfc8631e294df63458564a6f7223423c88da931f241c4c753798ee21dac2635377803607229baca7503b6187a9b9c9fb12b54dc69378690940f211c503536f9142232a9b6c0470082158293bc04324ed4dae3528751137a08e433785489203240410053698a5a1c229b3c47513f14d969b093638f5a230a9b0c88b078221129afc66d11954d7633888cca6b747ec5209257a4ae46c23f3c7090a621f9c2bf535993e628c29abc04301614d5600f81c8a6a7243c53d53518fee160a986c1f126194d3e3cc88bea677119c99d89b4a69b19449488863033e3c5410184a12697186c27b41018082040400c80b0a69313642c0534783b610d410353458a5e157a9a1c4cf0ae54d063ae89e914614cfe02384c4a67b04fc2c04a7183ee29c299dca790ea6091299cc1310b054cde0988188a66b075c110823ea66747ec50a86cca6631fb42c151e1a3c217d2997c69b0d9a0884996ca1523f608fa1f3c3e7047d4b0e05592c2a65704c40c252c38cb61dc496153298bee4c9e8ef8a170d994c9625185f70a8e27bc50253238bee477c50b86ca92db1a74251896d0bed259627a89650a8d4c860cb8252a63f07bc014531d9142233298dc68d0b0d4c663ce8814a62f1924368531581b200a2989c07504054c4643b930f8eaa2272986c3bf03394c2e39784c6a61314ac2bf53078cde15ca982c713233d4c0e36591e10bf14c060f7819c8c0f181c97fc4ef080102fe48389ea801302fc00483faa5fb1c9426352fb9202080a97cc2bb06f127e615d842e85830b044fc52f78f3a204297ac2bb06254bce4c78384a5df4bbc10352f180a61ccc15552efa22a286436852eda3f6285436852eb8a4615c2974c3f1060210b2973c69b25ad4b960b28580a5c73c5483b81c7098d4b8644e84a10eaa13d2916d22d01d54b7e48085f6a5bb23dc4d052db8576109a962c65b0ee24afe28d863711394ab63ed8570a45f1dc428c522d91fe247a915c8891139487e26c8514a42310ec95f51f5816a010c0238604a3e3010c0238600a3d307dc8eec0690c79476e2608f14a3a30b9488c51c385da440a84ac19f0c0941464238793117d29c60f8802894d7194444a850f1e2929962c7879d0a8e15c410489ec94c71ae48284a618d724b1252fc653255909f613e922e94af1adc8e14a518d6e42524aac6b712a92926141921e8a3f09f428f4a478d8a47a2522c5e323b928f635b91da921b1a544864a398d8248aa515c6b724210a3e38f828e81731b1405c48f98e1a23e2514c2db23e1289617191f48acf09f42b34a2384fa48b23c7c2790f1d287e32991d084871af412142b184f60ac2368c6b70da10eee13f83ba877309fc1dc43bd84fe0ef21dbc27f076d0ad613d82b4864309f419044b1892a12c2259c495096512be24a84ae896b125425a428d84f20a32149c279052515ce35c85728bf3178c2fc45f58bc617d2367c6b70d9d233635d88cc848f1af4123423f8d7a08fa122c6bd0489233e35d88ce91971aec46548d38d76234a2bcc6b90af115de35c85768ae31ae42b845758d7215d2148c27905210a2e13c828a93b3287c4ec49e3943e278a47fca5f11fd245e52f8916934b297c4d249e994ca27a247dca6511f5284e5328a56939f29944e749ad94ca26b24b1ca6512c527ce5328a3c93df29444f9493594a224d24bcca5112f1187e530861e832729840c9497794c225da4f3ca6b13cd24265358908937b29ac4f7467394e219ca49cc9bd1271) (q (ReplayFast.packedGroup 6 0x52de14a86810cea3c9c197833b066a3dfc7ca8f83296e202c7c888951f32230c45d8d8aa96f3e0c7c284870ef20e1ca5b8988aa4300dc1454417882e408c7fd82e91f49547e3de848d04a5105e20b900905da3e8a20bc2e505e63eba20ac4170c3a1052a8ec2e905de41f290dc65b0cbe02d20fcc20b03f103a601c84b1243603a2a8dc739233f1c4ca4b8037233d546628484eea87b50f41905517871237f415a46d98db21b843d150dfaa2e437c1f5913eaa2f0f6c1ec90d4a8e711c4a3955158352110452b55138cb209a48fb55118226166c9768242aa1f133c2c98572a8e7098ca39550d873a542e1338490879720fc1e554c18082057ca605507aa0e3b442c98ee09d9b169476655098b1e16547674ecd8b3216ac76655078b1a167c76b55058f021f12a81c0650416539a9bfc6510d624dfa9b8c6b326e1540626687d10b0d53fe2878725008e1322a78c65f038a41eca788604a57f196c95f54058b225012a7ec6470b261b2a068c19701a200a2a7dc6470da153e62cc87db29ee232c30586190d964ec42b854f794ee29e44fd8f130ae2182436552ad8fb64ab443f9392a9eb191c2d59450a9e71dac44e54f1911207b4a77c89d043253b602387250a1e131a082c32f00960412a75c1ab24f9532e5278a1aa0e71ac43598c948043005401080fca0cb41cc17482dd05ea4192839d4cb05de0b5c83954cba996419aa74c01301fd539e02180b4a9cb1004a71c199079d5386008801f0395537e007801b039553765c98c9301c6376aa6dc20f015d536639682a6a9af0a0c166801d23714c0e3209302a9ab24dc51054d384be0952a1ac64128695346071815ca99f051c0a993c3047d533605685dea9970b8c89754c99e2a073a152c72d0549531e02481cea98b198436554c38d2e1b2a09dc6970b4a1b2a09ac13b026a00a2a60c0c901fd52fe06680fe801b003425954bd85060a0418854bb894208dc8ea54b9809e014c3005427a84e1b32a5bd22923455116a228a16a7374e6c4ab54b592ae52ce07186a5273552c63368570a95f096434686390b0d52ae78a94ab20ed52b683b8f15033252ae02881c89be7119c6f993fca953177ca5085dca94f18e40f98581294b14cc01454a38b0a160c31c868d04b55286327832ca93f01240268600a3cf02440948180824f522c0938257a916096412b81f323cd527609181290051526e04e80910051513e025944ea8bf16b4a2f54998c921b32a4bc75f141e25aaa37c26328dd50660f1822108ce506412054958d161572a49c6290c72146a96cd41925b15246270812b0b01523e6b592d6a91b21fc214548b845607bc12a5489909a2432993c695264d4c061159300a90f075c52b548587ba1062a41c7c30ac928de48c8a36a903076ca15547f84561a422bec57d0bb951f60ed8a56a8f7010407f54798b1a51de2918574a8eb1f6c468531f83e64c7a956c5a10a46133c9565473825a095aa38c1ab0c8a08847884c7783b6075c63b546f88e251b60968258a8d711c412c525b8d72496a482c6a103b62412a34c2211439519e09f82569e23078c78892d8a8cb22c446d41f9832a07e2155c04f0e620aaaa31c1d71e222872a30c0511929517e04191a6a8bb198c366451191a2296436545018a22140431e545b8e921d1c31e5455a8aa1602a2cc6950bf1515e2d0897098af1904322864318ad51561b7857ea88b26f42a65443a8865112a29c87f28a350dc365544387ba510aa27c72d06760aaaa26c12f04a5512e0ed8204a88b51148895449894617daa23c0c51ba151161ec90f4a8870fb4876544187420d1aa1fc87f23ae29d2a1ec31f1315426e84d9053029e42e2a1dc5b10d9d50e621383f1061950ae0d48a56a38f06a4a1547b78f6e471aa1bca6f142950d66b5941aa867020410041d18d661edc2ae41cd83a2004c0e654318b4e038c51e53258356295a6fdc13f239d374e04382029b9b196c3b685149373375c4dc88f11bc526e66eb88f31371372e321932493af06a421a8a56801b275c0064d11809603f24dccdd711d626e260dc52b027e161a4dccddf182e344460d8c931b9637846eb8d0f04c637946eb8993142e1a840d591df0bf217dc38d8495108e286488a8a151482100c4248ae9172623946f388a11b9a26e41014dcd8102020c6aa8b951bb1372e6888c1b192637846eb8dcb0d4206ac4c98a1723be17e44238a19222a2e4c6e481db24fa295c1018d55010637ec6ec49b98c3a10a446587d70fa627a44dc84689b97098c6874d119bbe324c11d82711836305c68884031bae123c4728de11b9611546f24dcb83ae06ac35085e30286088435e899314ae285450b8a1923f61d448ef9115047e08e42fb82030212036c05e802d00ea06146f38de5114219cc29d8ddb01d6172448f8dd9134a021c2234d1183ae06ac35085e30286088435e8dd7091e239468894311b9e374c4c98a571142285450b8a190ce647ec3a891df222a08fc11c85f70406042405e80db005a14ec03a81851b9a03ac2e4891f1b9626940438455088d50c6110909708ce4a247004d1183ae06ac35085e30d7a08ec7018dd52512264c52b927d081a285450b8a191aaa28248ef91150bf217dc101884709d237ec688542fa22a080aa16c1af285710d41025429a366509e9ad8a14a84b16dc2c15423808e3252a10c49f0d21) (ReplayFast.packedGroup 6 0x3ed245ec6c10d862e147a388bd1f661d1441087f8917b200439f88bc970b033436086c506c60d9c7d38fb30906200439f8387131a48c415a805700b60504540c15f1e0522f636086bf00be545c0a18149029a3c0c7d685131062177a1d4c1611ef10c7e2c68fac82230a5435f8d8702220ca41978331296e0a5418f438d890e3cca18fcf3f071a0ea418f83a91df622f40a1816d1e460164540835d06ca3cac7a08abf8e7e2004a8b4a818d8636343628d050c6618d479b84672a6522f63618d8d0d8a3414319863517020524791835f06c610c4a918f3687531b04362817b17022a0c79180d32a5d0e363608d830cfe19d479d856318210446a5b82950d8a22f403a8111033e083c1c68d05180e075c3248203128e1d44640832d84421a6c11c4111822222f479794b7052a1afc3628da908fe0cb41388143074e05947988f23018a2afa196c295296e044445e86751b5211fc792829f07a21b0433f86bf03f6099c799832d1e762a041a183a90bba177c284856495033ccc41686c10d7e17742ef85370aa613942898f391e7a00f438884b113a6269c226432d9b521b0454083911e620d0c5c1832d170a166c2d38da0970b1b0435f8dab0b22368a196c5890d8219fc35f86750c461eec196855f29fe3cf44078db30b3636b25c1c6c10d7e2e145c48b830b321eec5c54a818b121b0433f86750166018c7918a811e620cdc1d4856317912a060a68a809b531b0435f86c504e609d4054817b02f23ccc79d8f31090e36546c985931b1d22f60888da91e6252dc14a88bd1e66121c6c588eb1af922f6a988f43117a3bec31986c30c6a1b143118f33090e3f5410c83f1038a0e346be848d1a0a36346c2842b14d235ca7eacf330c661b0c31a86c51faa0fc41c68d051b1a301c6be8649091a509ca99c42b1ae554c677d86350c460fdc10c8f331fab3c940fe8c069b530444a5b82950d861afc31a86c50c460cdc79f8da91b1622ec7a1848f11ea0fdc1d5821904e136a634086bf0c6a1b1433a862311860fdc2478d07843209ca18fcf3f1df61a0431a86750c460fc41f98f2511863d0c10c831f1e650e3635f8d8682230a5435f8d87066a0e34a5b829502221b045418d83170205dc07c9005182316346c0431f91763042088c33b066a0e348058111296e0a5436086c51e9e0584064814100ae01ac7dd8da91a0e50dc7ea8403056225bc18f8a22a86f1b0c6c64d078d821b14683859b02b224bc49a820914361b3c3688661286d3f567ea952388ce35ca608c1fd182136a619a8f4f02c20a545c04da5942a506a1c6d4b7071a36a4a918295067654c46d280f9170136966d28b80aa631b045c2817702c23d647aa8f51101a121c6d688f11b2550de30485729b4b18c4311816f02ee05847ac8f55101a164c2c68d9b286e3692a91cda9071a52dc14a86c10c621afc3118dab171205bc0bb80f902c2368c7aa858b0b1e367c6d994378eda14726d4c38d286e36a2a78c86b29e1506e320941aa86f0a543618d8d052a1afc6c3814306760a54150829f05021b04340867f0c661afc31a8fd508be119c6c18ae31ae6166c215842f077e0f0416382c50e1200a43c880c901e61fa42ee8f549fab1b047ea861d048a47ec50a8d830c16166c3684fd58d82360c2cd8fd51b161a6445094370d9d3f5634086751b5f21944614da9852a35e63628d04871b52dc14a838d02de2e1e5418b8096f31afc362827495071b043628d050226360a1c6c111018a52dc1c6847f1506050c55fc385131248a46e84a83a96e04441c6847f018a0cec14a83d10d7e1b145c081491e1a3c743bc8321130226944d58270931f548c81b438d8d7e1b1413a833b052a0a8435f86c502ee03e413986810c6a19d4311821907ee071446194611afa121c813902d2042407445d853d1d09044619d94b7052a1b0435f86c52a5a0e340888f07131e3d340a48a8304ea05dc07c8fd91fca121c6ca8d930b1a3642541cfed0d0218d433a862304ce08641fb8ff5118622ec5c6498f9fda1b0434086330c6a1b1433a862302c203240a0806b1f723f6410c83f707e23fd44618fd5085a22ec2038d7882230e340fd833b1fda0a5414f83d10d821afc362816f041e09d47ec8abf01e60444a978f4c82231b043628111131e2de408a8b84931f1b04362810b021a341a088c47f1eca1b0435f86c50cea188c4c780b300ae019c7dc827b150205347f285df0aaa1fec7f08601070e125401e898d022223fc64381a51b512a0623f8385131a2694226498f9eca1b043628623065a36bc5bc8a83170a2d9c5408b87022e06940d8898f070936be36086c5029a3f942e385130a123fa47f0880b092a00f40888dac957f05bca608f4d157e3f940a68b82957f1afc36282750d8223c42ee41118226044455f8c731a120e1c0d2898e871b36bc1c68f64aa5f018c0a04b838d821afc5c48b850b1a2e0a1c6c33b1fda1afc362827304e211fc0a1816f02ee03e40b08f071fca3d3402c802f101a0e344c689170116139427684ef1fc136be19d8fed052a1b0434086bf0d8a19d41fb82711fea230c0bb80f911763f946da8daf0b1a369aa96c3291fa20cd4797432986520cbc798552b8c6218cc31a86231e623d041ac8f349eef3ddc45d8f72aa5314f45cc55279176322aa92c06b0859548e825836b1f9150f6062943d0709))) (q (ReplayFast.packedGroup 6 0x1b0435f86c50a6e1c2c1c481430bb2206c540cfe51e2e1dfc18e83211eaa02eca97481b8d821afc2d385910b463b52385c6c10d7e1b143fd88070bae3f9478b877f063a0c847aa80bb0db7057ca9745fd92223c1c7f485131fca201c1c384871fb1156600283d1009a156439584c709ca1c2c4c785fc800b0f441458005051917f6395804d0ab2131c2fe877f12c248a436d470b87a213944c785fd0efe00c43858a85051517f67f4881b0bf9263e38988050e72525c146470b89ca0f44018828b12d225ac48c8a0f0e161c4c40287390ebd1c2e3858fe91037141c7f2880702aa0e22385c4e5009a0c8405d80070116050c07f46dd92223f8236dc04d0ab2131c8d185fd9e0e143c7f440058e3a1c4c38f86dd0db61c2c1e8802b00060014018803b0bfa0c844c0899510363dbc81f83f5077a405240dc559098e206c0c6904929da3c8240dceff0a1e3dc23d2c279131a26249039229051e0a2c1468003006200ec38586db0e261c7438c87a106660c842fecfe11eca3fd42ac85fd28c11e8640d9044871b0ea41bd831f02220f441a387a10ff60e344c692070ef30a2c3bc828c871b0e341c347a187a21e84146896912c627544c5838d0d821afc1c38385100e050c79d85df0bba154c27285371e7200fc25847a18e261c7479e88951e851de638e8f430e263cf438f8f39006200ec77d87a51e490ea631886330c6a188c5408b8507520cac1a58f3487530f4418f8b85075225849148a810f42263c3bc8d5b1b423d4c1ad90389b430d641ab8f5a8ef31de46d0498f9fba0d647f84779818a0c843bc952b0672263a3d0c3a912c248a491c87a10efe0c741908007117a36866d0835706a23d226d0cf5306a63efa5c2ca81063e04441e88f311ffa368419f8fd1170a258491c92291b4640341b5836f1f76356c7a74da38efe0c741908f4f000e0da445e8fba9b432a047fe8f31063e0f44199900b0e320a346cfc96124720d8c1ae83651e9e3eec8068d9180be22f2541c48d1f052a0618f83d115022a0c19583a912c248e46c88349069a3cac7918d9d80be0ac26c8c32b06923cac2048f3295072a0418f83d11e620ccc8058719051a258491c8a831f762f242048ffa9793489c158873f00be40341b38f4e95070ccc805836106be40347a78a8305760f4438c828d12d6290c4b489190d821b0c3628bc91a8234dc69484630fb634c44788d3c97931b0c7c18bc91b22044c5d684671785364636086c31d2230462338e3e97931ddc38c86c10d7e050c0b781771e124014018805901161ffc2b587a30b3e3a2a541c6c11506360c5c0856b1f0605dc8024b878d861b1468295231b192a0618f811107a22a04798833f1fa22e144b092392452244480691a31ba21b8400380c5056a3d3c1b68fba970b09e431886330c6a188c147828b121647ac01d900f0ab206347b343a984f20a3c145828d006200ec389871d0e320ea440d83391e723bec79287a51e852a0636186c5071e0e444f9cd7d1a0a11946c6481b9e3a3dcc826903d0f4b17f4a7f47a1872a0e441c986c10d7e3cbc19c8fed0e321ddc146896b1486206c3d287a10a6e1ffc2ee8fe490371b0c35f8a8088bb017c15a43a9a08a0ce479e431f82223ca422e831f07523ecc40d8fa3071e0e4c1ad8b871e8d206e2a1837b067d150e3a286c10d861e0440d87f887533e7c1d4847f07223e8c2a18fa7091a3de22a1c7d10d821b1422f891106ee0dcc91480c900d626240a0814307090ea636086c30a860ea47d1838f072a36346c187db1b110ea63e886c10d8a0dec1bb8373019201ac1d481408a873e7c1e8854313e63e8a2a1c3510a861cfc7cd49f39f3e1dfc8d192291312260c4d886c30d7e27cc1c384590ff62a0645a88f4917b1cfc15a431f863e044479486bf0d8a2e145e48f78863f22f422e81111e521afc362831f18220e4419f9437062a01041c89411061e0a0c7bc82bf1b390c7e0888f2908ba07ec7d78f9f07263e8c5408d91063d2a060a1877910160e244c68989122e48a41908003000e03140448a811e8d364e3bf943c97931afc3628bc904e20e840b78314917b044422e8f29117a3ec418f83390d7e1b146c99411061e0c5414182bf00823de40b782711b3b083c20083f90e5220fc1e7801f004e03fc6cdc7b10e11364e36086330c6a1b145e48d911ef212347d38d0517022a0c2338f471ae603240a0806b085d36461338f7897933ebc36086310d7e1b143118f7904e203e40bb816f1f5a147478184f31b3e36742c68d9a863f04447948fb106723e8c7d28487063e0c545e480a70d7e1b14608c2751ef10c7e36086bf0d8a36546c98f7904ea03e40bb831f1b2122f67d7879311792f2635f86c5170b09cc7bc48bd9f3e0cfc1c78391170a22f46be4b8586b2150c39c8fb2917b1b147d384651a09150e1a8835906ae3e6c7d98f4723fe150c18e445d82223ca4199832b1f623e8c19288bd08ba27ce2438fa488bb0ccc7d88faf0e1a0cac7d1880b064a1b0435f8387131a262c22e923113e62e145e48fb3106e1ddc39c87a30ebe14dc27285d901ea05cc78184f11f52131c47c872f11763ed25e4c36706c23d1c7cd8b8b80be1cec15a4b859f62202c1c3898d08ba1c343ae86c10d861cdc39c87f91f6522f61e888bd1f360d841ae8fb31f4e20042418387131626b422c88bb112a) (q (ReplayFast.packedGroup 6 0xe2600283d10afa3de4a9089671362115c11a89a7212e111c7c241118afa001406d83d10d861afc0888b790286206c3d28393068e207c8098fa71ffa54844b389632482262c1c487fb0f7223d481d88b50e3a20ec427481f8d8a207c45ec46508c634a240fc6c31c921b0c36284611a81206e2be800501b618cc31a842b085a0d441ae833c900f3e8c8029009200213aca8d47b98d861afc46088f4822318cc31a8f850902121c7c48f8302221e9636186c508f91e867c184871f091cde35f86350d8a188c1398275011e0862385d00d090e40a2370c8a11ab11b760b2925f064603622bec2950ab2001436186bf0d8a361c6828d8d0afa11f46b98f89190209cc34d9427046e19047b681c51b0915f614a855919020a543618d8d0d82360c3628d050d7e361c00280db0d0218cc31a86750d364a241108d59180e22846c5929b1b0a19048d99511142a2e048fd8a410482187446883930fb636243dc834311860fcc215835d0859156636186c513e50ea631986c30c6a1b1423e836908590e362338d308667016c45e431f8d861b1423e835d08062f247dd42b18d7e1b140a182751e010a3e35f86c50286051c13a8f4484f311f4088c3510859001e41d83b8800b0c7c08883d107520dec002800700620a2c4b08963247248a44c5827905620d1c7a08543051e3cf2158c111063e0ea4002800707a200c41458961247248a44b1898b04f20ccc06682b0862f016c15b42b38d021b0c35f867505650ac634086c30d7e19d41588385071211fc3fd82b39b5e23d2158c6c10d8a050c0a482b302820d9c1af836300ae3f2c81c82b1081240a2159cf5b071a0e1c2438f5084f301d41bd8279067e0cf42ac83170dba150c188857d056605247ab8a251e910ace3c085430d821b0c35f83890ff61fe439b82b3144a203c7e285571ef605dc2ee457d8a8601d436086310d7e188c37083890ff615f407c816102c614747c78ecd2a1236aa2becb830af91b860a1815506de15f43fd881f070e120c819457d8d8a1b04064814100ae1e0436186bf0ff21cdc15a8fc50aae15f236ecfcb00b60ad437091a2862f1b043628317019201ac0a0814306da0da41c2848320710c5e36e83171eb51b7636086c30f021d3c3fc87fb103e0e240a481551ea915667f885431fd228947dc836b06da3f747a6848302920e12003c00507520dec18f811107a2001c19f833d0bfa3fc478f85590db63d6c6ad8fcb00821b748238713051a1c2c4b046dd80ce0c140598513208605345c146db8d821b1436d45fd8d821b142a185fd1fd23c6436e86db1ead1b762a18d5b1f8e1b744c4870ba4520c5a2fec713051a25844b19229131617f4783870b062e3bf2385c6bf0e161fec40781070aae058c2be470b870e120c1b78f0e8bfb1c4c146896313161b0436286dd0f4217f436dc0c90db517f6389828d12c6262c2fe870b070d1e8636086bf0aae207c0b985dc8bfb1c4c1468963131617f41c4870b901e3f947aa8d5b1f891b763c086c10d860db43a787f90ff6207c1c385fd0711001e002831f07a2001c1998f410a863cf4389828d12c248e4147c28f06c23caa147c73b056a017c1b38f22800f00141d4837b063e04441e88347051e258c4c583d1000e050c1c4828f12c248e41c68f1f0ab305bc7cb400787a21b0435f8007070e1fec147896124720e3478f904b1016203482390430a26177a1c6c7fb0d821b0c3c683610ff20d9c39b87450566202c7ac845d1f910ace7e3845d1ead001e241847f07a21b0c362828f090e2584385901924720d8c23e83651eb6100c6ce400587520c7c1e886c10d8a0e343d280050666033400382b30ab20e1c36e814106c6018c2418f0e8dbb0f4418f83a9071a1e940028333000e0acc2ac83870dba120c243870a8ab320042ac8f1c8dbb1b7452e828e8567050c159838910023c72385d01906ba3ef236ec7d106f61b0c36282ad0e7e364491383791eb2100c400847d08fe0e1a147c279051e0a2c146890b00761c4c38c87a08bfb121c810814d1ea10ace0a1817305660e222acc6c10d7e1fec40088050566177c2899044800f0ccc1e887a5000e0acc1c38389029205547aa848306c640ca159c80710024102003c3d100620a2c4b58a4312d224644ea80cd06661e9400384e5131e0acc2ac814302c60e24045880100b23d622acc6c10d7e17743fd8387090e20c481142b380621b04362853701f2155415983890116200402b80590ab10ace01886c10d7e1b140a482b304ea09c423f81fb070e023440080570ab305047ac42b39f2a3e2c38c84b0800f1b0435f86c5000e14dc07c85df0ff60e1c23f82751f2a1ddc15940078d821afc2ec881b0bad00161e8831f07520e343d2837b02220cfc002896112d248e491489d51232156436e871f007e17f4385800709da24442ab8a80922324447f240078d821b1425885371502001c0a1814902aa3d54064814100ae01ac45e8fc4800f0e240458807000e3f943bfc77f06412a0636086bf0bae2e1440dc7fb02860e22385c0750d8218c435f862309ca145c28d8557105217740a1817702c6022c02c8f448bfb1b7401f871f0f4a1c2c272898f0bf91c2e40d84b11b42201c385855701f22a026d0c81b0d821afc1c48143170a2a042cb85ad1dda1eec76f4b858d821afc2ab85d895031b043628a809037) (ReplayFast.packedGroup 6 0x3aa47c18f8505ca3de43f183f1042e36da754c6830cfe1afc31a86c50c4609cc13a86dd043207040148323024603bc06c46dd8d0619fc0b786dc9b6f32dc7328c3f03563d726d6c67f0cea03e42af85650a2617348484dab9b5636b417290050a7e3cc26d6cf330a7e40826d5cf290a7e3eb26d4c6310c6618d43118fa923d60b9480e4da382263d126d0c6c30d8a207c6d0838d1cd9368640f8e38950b3e8c7e88f4f201a00dc38e831d150a0a4a6cfcd9d1ff63e8c1698fba9b3b36747cd82e51f79367616c82d11f4935e67df8f0f18231d2c5e4c06705992eae9529292970f3dac16c8f60970b411c1799028970700dc1494b4f89ce0c725a5c1bb26192afe7bd82d91f092a063198635085d29b681682d91f9928365368a0d1e3129b617a82f120451e8e2478f888eef1ddc3d147e18ad61f82506c2f305ea3c3248bc6bf0d8a09ca488c91105ee0bac7d749119e320bb47814567808602ca18fd02d1176409a08ecfc911763f32088cf3305b23caa002c11108fe001406d83d10c6618d41c8811d067a0a54488831f1ffa3f445c3851f08560fc47b3431f800a036c0888391023a0cf41a1829512222834150829f050211fc3198635122e159c5c0812302520c7c37a86ff0f0200a41b982cd077e10aa2b3c385131248a42b38fdc944b0fcc44e4a0d8d821b0c1b883770f021d3c40e87f8922f244400280db02220e4408e833d052a0a8414f828106861a0c33f8147122e03647a983770f020c7a48bc1110722244400280db023a0cf414a81430922053c14f89171e0e018ca6d8f65135708dc6404917800a053c0a1891101b604441c8811d067a0a5414f847f07a2124448b8f0f00c6536c28f8f6c922f0f4436086330d8618d40cd8b871b1a360c2b3842b085e48a41f8836d13123dd43ed83869223001406d81110722047419e83d108fe0a5423689110d861b146c68d051ae6159c4c189b108ae293422c4911891a3dfa08ec111072211fc00283d1064604744888295122e26ac7fe4911823a0c8c0888391000a0f444888a0d1f463ff46cf9520941b11fc1e889ab122f123448b49ab8d821b147d3952112c6262c91f83851ea6050c0a7814100c63c3a48bc4911ef20d8c1ae83652a423d147bd89f31f2d244608e811107220014198891106c60d741b2848d1f063d147ca8f7b1f2e051c02f8abe92231a0433a8ffd206e35e448883f107e63db4461903b046e549a488c6c31b1a40dc80986330c6a10ac80c8d73080e3efc6408361044240e484b880111d623c46db47e38cea188c1f883f320ed0476191832502220e4400280db023a24443f183469223117c08e8325050a18cc31a8623170e2b8c215842f07820b1c3848729100f1c8444e47e3850a0a7c150831f88be18cc31a8b8715c610ac1df83c10595047622f832302220e4423f800501b61afc362829528821244488831f100e0d847d18fb31e8e48fc4c689891316269448b8925141a07fc4d582bb04e23d1c05e8fa3028e036c36086bf023a0c547818185104e00b402c808b01d6139429b85d6823b1b04182817b1f5e3eb439c88050ad61f8c608811c93573e941e889aa92231b04362835f061a0594a97480787a20014a908963131625a44918967134e00dc088839109220a5406d9441064611fc18f836112220c54512923f1ff640348048807135629b2403d0090e721fec3dd87b5105a467c40384e5008e131a536c0bd0d821afc3628a5d01d614dc13880ab02f6401440195070ad63bb252ec6bf0d8a050c1384a259e9e3d5c7ad8805070d24461e8952112c6262c4b48919124600dc1828827122215662ac8f4f1dfa053c1c245598d7e1b142ac827092230c1431a8623043206ec0e082b10afb22541fd4559817a036c36086bf028606141c280eb1e1214dc02c808b09ca175a18fc30f0a860de2088c1110ab20e3c3d2831e8ab315642be83d1063e0e4c5bc8f891ef20d5c1a583511e8a3dfc6ad8f7a863f04442be800501b60f4419e891106ba0d941b1870b144a121c7d1831f14ba5482512cfa51ea23ef4a9089f394ba3642488c11112173ff424390188f4b120c2408ffa851f12047c241119afa04442be800501b60f4435f86c5071e0cf4191828f16f21e9413942b1850e0aec15e82b129c51e9614386350c46029c10c830d0332070415d82bd079e0ac63818028851f1b043628f791f0654844b1898b070a050c0a7828f2a5e0ac21c4cb791f1104460888d7d022215f400280db07122de41d18347067a1e1c14287a50d7e2d2c1fd8dbd0eca0afc18747a5800a036c2be838916f20e8c19e8285068e1e1c08886c10d861e9475f89111d961f0c75b86971215244608886c30d821e9475f800501b615f41c48b7907460cf414283470f0e1a64485cb4f07f20fec0cf884710d636f4762876526060c542c980ab1d5d1e9600280db0afa0e245bc83a3068e1e4c08886c30d7e1e9445a88a10d3223d441383fb062a211c43580ab117e29b478986cd2366191c754481b975654823d2c00501b615f41c48b7907460d1c08886c110361e9475e88c107f5206e088857d0d2a0fec432886b1d851e9600280db0afa0e245bc83a3068e04441fc83fb033e211c43287b910d63b0c3dd93030b1a3ad21c4c1110d8a34c408883d1000a15f47bc952112ce26c43d283890d8639b23d2c3d108b1))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c06c41118322047400282cf000e0444236874b059a123427342cb9fb2147c7b54191800e2a0c088411d800a001c27e8111932a001c31988eb000a18d444a8111085e0644165811d0652406416c8fbe85973ff48078abf20150646198854306e5044600388f1112a265415082810c6623ac340847f000a0b3c1e886c10d7e1b143a5877302220644166801b003a01ac197819f07e221143848775064a0ddc2a1834301b6268c19482cb234626044c189a51362115c18f8ab11c7e34a47218e4508920884324859914792ac62028ff705e23c2a4d1cffd20320bc4787432f800a001c24888f1132a188c47586c10d861afc31a86c50cea086483b83fd079e1bf43fc8377065e0cc413881850b92268c558843b204e40b480c8abf91760ca2558c6c30d7e1b146268c49188e2ff45348c4e93471b0436186bf134638f47248e3f1c8632b472286a514db148c45094f893471b0436183291cb6394472e87db207106460888005059e001c478899505421d2c3b9889509220a7c14086810c6218cc35f86350d8a188c162842b26c20efc3f183f1043206444d183430a8609c41bb812302da00a424d8516934718c431189a30a2e126c64a80f30051268e35f86c502ee09c2088c005059e001c478899505421d2c3b9889509220a7c140863311d61a0423f83d10cfe18d433a806714d6144c28782cd080610ac9b083bf07e204440c88a6d015e07ec558855d068603fca60802301761c243ba8abf089226844d19229139e0c847f68ff51fca3f84a948f64957f409c8108f51101a05345df4ab18d8219fc36286750676150c2af83770f8a05043ba80bb156211247ec8f332032066c7b54ab19342268c91489cf06423cbc7fa8fe51fc23d9429f8b9894db1dcc287816f02ca36b41a18a23aa0a0dda4cac007000a0b3c31986350cea105c6cf89510e96019c166846d085612441df88950802083c02180b514d6072a4a8c951132a3e8c1758f08932b0bc41728f0292a33fec7d282e71e19245e28980b28e6f26541dc44fd891a2afa273cf85157e0bc40338f00823b29b408e88bb05b2409a194c6c30d8a391c75284671a7d0b2e7fa88bb1fd9064614086810cea0c94191832f06620b2c4618b3d1eee19d433f849b0aca06448268f43207e151411b8ab08323126c45d8f3f207a08dc2f98ab482230a0434086751ece403c0888fd12a5a0c941918331046e0b2c461900b11762aea088c51f1e620cec80588bb09ce288a003c6c50d8636dc0888ffd08fa001400384170322367a088cdb7000a0ca4003811086531b0c362847d169e3b32003c0070f4236dc27e83291f1113f60038abf00090ca615082810d020b1c162835d06d20dac1949361161e1a0433f86c30d7e1c243c887ab237223d2194c29f05021a0c340867f07ee4c345878dbd00521e4419d80d8822336dc00284171b3e2d3c0888191883a15f2088d01905ca3e9a003c9170322044424380051b6e0f4427e8b4f0322001c10786dd022215ac1948ffd083a22541fe4329800a19fc31986350cea367c21683f30fc653fc1ba832f066215942438f6706524004807900b046e17cc2a28ce48ad705945bc411187a200146db84fd03221b745a78683000e083c98686330c6a40647fd8f6b0ad6367c216828107e61f8c53694ff203a17cc08886db065e0dd2088c00502221cdc754823715691b762a18821056515ae201841d06d20d741b58efb0e15001e0c880051b6e0f4427e8b4f08061b0431986350c4608640cf8b790376071436e8ad305063aa45c2842b07520d741b5870b000e0dfc2438f51163a2cd42b588312041001e35f8f4f1fee3f4418e8981155a2c945968995000e25425c2c3f1083a3e9c80c82eb1e1d2b4e31986351b3e2b461f8842c8dbb18c431a8b84832300146db83d109fa2d3c31886350d8a188c0c88ad115a61b7410c8b7903763aa45c2c2c5025201ca36ec6c515a62b44341820f261a1b725a7c2cf0d861b1423e8b851ff906461e880051b6e13f416786c30d8a06445a7847d170b406416c82f11af12d3e00286330c6a2e1414383bf169e406421782e505e20b147d38f0f0fc60fcc1f88ea929fe2d2481d8f6d0be640ba5c2c6330c6a188c2168283058a2e1c10c81bb17092e1e31a8633085a0b141418683041e4c345c2cb0f1d512d3e00286350c460a1c20e83bf1b3a1f8c1f983f114da08645c394ff169e407416c8fc083230f440028db709fa1b0c31a86c50c463ff423e8191050e10741df8d9f0fc60fcc1f8900f04323d9ca7f9001169f17cc5a486dc83231b143618ffd08fa100c31986bf0c6a10b41d48ff706ba0dac7a78fd1201a2d3c18e89811cce39b44ca869911420edc0c88d5889fb1b0c3628b851ffa3fec804847d05c20bdc2018fbb1e120da41ae836b083a083c7a78fd1201a3fdc27e8f66970b1b0c3628a0d041e3b3423e84031daa0da41ae836b083a2e1477d82f3202e3fa47b884fd1ead3bee7b58f511fb2404427ec18f063a13f41db4ed59daa3ef416e90229dab0b641798fc69d9b406417990348dbb1b745bc4ecb887651c255fcabf1f053b1637c82c900513b0e0208067015e0b34077927a9d7f1d2c1664ebd859a0dd275bc06700c60dd26dbc7a51b6d3ad6014832306793abe19194169b6f2c2c5878da108be001431986350c4610bc21582c5077e) (q (ReplayFast.packedGroup 6 0x122c194456b8cfe19d4289850f0abd13f6002816b1bae1e8c194848f08be0ca41ce84e7000a1b043618b931bce377408984671e8a37241a98a8089cf00143628d0e867301d40ae4329800a05ac6eb43278c6a188c9df42b38f221c22147c6310c6a4f1213cc067015d066e528848882d71b14361847f033611f41e886bf04f20b3c15d832702d60d5c1cc839b06520acc47a828f06123d147bd8f7f1ab63de20b5c47f0f422de43d083270d8a1b0c23f819b08fa09e415d816b02c205bc1ba86dd06250c9e36286c308fe066c23e86350c6609e415d842d077e0a1c0b580050c6203341a58363064e1e8437f832902de01cc186804b005109e600282791aa90a3e31986231182227213cc47f033618cc31184e70f4209e41a8828f144a13f2147c19b08fe139c3d0827908be05ac0028339051d139e23f816b000a139c2b5833912a205bc5bc456b882e012c15387310f91139e23f84e702d513f627e856b1f5e0b4c7e3456b85c20bb47cd44fd9f7a408c16b8fa489cf05d45bc43a9809653620cdc19b02d611fc35f86c5075205d413a43a98f4a242a19cc727063f012c153428f8d861b147c48f791f0a11f4169841d1ef505fe2328c6a82d705fc147816b1e8a3e241ab87a082d70a3c0bf847f02d60c7c2b584e712160ce41f883a8867315ac00289511aaa0da4186431f9ea2121c7a7416b88fe2de4147817f000a05ac0bc8f531ea23bf418f83391e8d0a3e0bf847f051e1e945bc816b09023d42197c2e91aa90ca623f8b78863f2de40bc84e707e209e2165c76f11e9064639384fc82ff06440bf831f021211fc00286330d8618d436282cb065e0a043968329104e13f43dc84e707e227d4974847c86531cb45bc80050d7e1b14385804506520a9a385c6330c46139c2a1c3f71139139e35f86350d8a188c683432f8212064418f817f0596150c23f8b79000a1afc36284e7065e3e9401b8ffb08be11fc00283d10d861afc362882711ea1ee445a902d0e3a0a4c4b389692482248c4278855113220e435082351bce37846ac8d0e89cf042418f817f0596150c23f8b79021211fc00286bf0d8a121c273870b065f105c197470b87a21b7441387b9201e0d7454244e79f4611fc00283d11b3e3eec6aa9521061e258436e92391b221c2a165c47f0596139a2a1cf33090e3cc2165c2b316f20014165854310621c9c0c284fd861613f22a1c6330d8618d436287c907e610b423e42cb85662de400286bf0c6a1b14311854306d620dc0bd82cb0f9318cc311889c8a8720c43938301030a13f602282a689cf11fc1598b79000a0e2427e84e68a3f0c1460844fd96f2001436186bf0d8a11f420e8d9f06523552273c47f16f2001415983890d7e1b141fc820f04e50e260c2895110620c546aa417f863e042423f838904f22de40bf81790d7e1b1413982870d0218c431986350cea188c10c83f503320704461882f113a0d4403987210d0619fc318862306960e6406c80290df2126c28b8772871311fc36186bf071223d213cc6330d8618d43628278871311fc1cf8b78863f0c7c79b84811e650c7e18f87a5063e242a197cd55062a0ca60538272863f11fc5bc817f02f2050c1e8831f051200dc194832f206640647879035122201642799521011624644b4432f800a1204786902305de0cba194c0bd08fe1b0c35f883311ea2254194433985d60cbe1cc8d54865300dc0a1847f000a0f44194871d052625a449180e70732204a194d03b090240b218fc17f02f211fc002867f0c6218cc33a8623063e20bc3dc889d0e420ca418492090a2e157c3b986f50f910ca67d384811f490c7e0bc8005056606741d788331aaa0c7c4888fa4863f1afc31a86c50c460b2e1fb8d06833b1a0433a88c3065106460c887a1021211fc0028f85033a12047c486c10d860e7c1cc835910263e5c64f8c970fb6326a0cec0050cfe1b0c35f867511ea0c7c1658329033a060c2b1886910d6508a194c6330d861afc31188f51066227218fc6c30d7e20d447a42cb8d861afc41788f4832306447cb87a106b2066e1478f8883233c9c23f80050f4206440cd9209076606767c58f270cfe18c433a8623106620bc41a8f910a2a3e542b28f8f09d615146f5419b8d7e18d43628623060e086c7808f85028a12045bd8b69173e4a245b14191800a0f447bc81911efe066c167952112c248e46c883491ef5066e23f8d5507660d247bd82d710663e420c8cf79006e11fc00283d1063a2604903952105260b3c38987191f223e543d0882b07650016002839307222de40c883571e8a00141c9839116f206441ac834b1efe3e5c18e800507260e441ca82b306722de419b86bf0d8623d443283d11302481c7938f991ef21c745c14191832200141c88393071106460028391072a0e4c31986c30d7e18d46d0842f08560f041638283056623d48dc8b79051e2c3a08ec6bf0d8a05bc1384111864600a2003c74f059900163418007000a0b3c1e886c10c661b0c31a8623132a0a0414f8111113a0fcc1fb88f1033a06447fd90091fee0b8417b8fbb1e12019c08e842b1ffa0b34202874f1c9238fc72287db2019064631a8683033a18cc23f82cf1daa2834033811d1d9a10ac166874f1d8a0c8c1bb86db03220bcc7b88fe903363cf20c8c2cb1e65047603386830cfe18d4236848d06ba0da41668d711d8a) (ReplayFast.packedGroup 6 0x28a489a82e720f11e8624d849d0cba146a3c8c8cd0ef3187412041d18b9a074231ac88d0c69074624d849f03a11dae34b858d0a465114a0d471d93de286a370c49b093a02a432e851685ab4194840913d05aa456a36dc49b093a3732341c6510c0119fe32f85eb093a222431ac1ed0c7918cea1a82408c4707d421745fd852a0e8418a4533852a0fea092c1250a6616022b5c69f139617e2273c5a926310c9e354860083271d949dc40fd81fa001431986350c460c9c27381930855139e2b584e7000a1b0c35f8de71bc2377c6e49419192515ae19380fd038a1f8c43583fc8ab3379c6e490971bc90c9e24583290922139c07e816b000a18cc36186bf0c6a26e43f1842b1bce305c6f08c930e3a4a22147c2710921064e1f983f1043204760c8889c81fb00143628d0f09160a3c08e814301fa00142b58d550d860c9c11081930f46156434d86cf142a47ec2fe867f022608fc0f187910e3a375233fc0050d8237722fecffd1e6e051c121455983260c9c1108329051e04740a180050ad6355435f85590f22373a2acc6bf0d86380c3d186c108ce425c8198e0111da177a0c9c48b06520a3c2488193000a15ac6aa8389815a1dc418a4327800a324a147c11d028603f4002856b1aaa0ca424586350c4612343e4821b015a1e8c7938f831f1e051c3f48f4510620da4187419394ba047619380050d861b141478d1d01fa05ac08e8c9f0442308c35f8e030c921a6c0eb8af50d8237e4579856b1aaa122c1e886cd2512285450c91fb222a0e1411f898d022a045c903876b1df23ca47d28237040601d4016830d11fe0aec0c984051ba90c9e00286c30d8a0a3c68e80fd02d604741938c9f0442308c35f8e030c921a6c0eb82710ad6122c1e88f311f4600dc11b952112d2258c491891913161b3450a8a1923f6445411f8203021201d41c48558851f05ac07e856b09160f44147867f1e623e8c7fd952112ce269c2fe86db08ce111a33fc3270652123414780fd02d615ac24583d10db6119c1c2898d240e26943b584471f490a3e3628327023a1afc07e816b000a26e4138856b1aaa122c1e886c10d0619fc5608bf71a2e2b0c6898c751326286c52787790b321f6c37087a1070a2634903876b1e523eb411b817b02da3d7c186828f037e071c1b093148f43205c802875502f60c523bcc329000a1b144788d188ed754843bc46e182d60f447a08fb31036403236dc16b07a23ff47d3881b1e6d17f63b5832781fa15ac245816b07a23c9c7bc881b1f050476002856b1aaa0ca435f811d173e099c193411d800a15ac6aa832909161b0c31a86c50c46047410d830d143e099c5ce8ba516f60aec5c88a6911d62e8a08ec0050ad6355424586c10d861b1403a80ad014e1e8c5cb8ba517362dec267864716d21a6c11086cb142a28648fd92a5236213e45c88755282103f6002856b1aaa0ca436186bf0c6a1b14311811d08be1e9407e87a1064e085c10d81c50db617f45d286e1173d17f622f86c10d861b1441787b91bf2344c6fb85fd192d1ee641786c30d8a368c68e8d1b1a2a19043dc482f8d821afc3628d171b4637d23d1c6c10d7e1e8c4178df50b2e37ba417c59b0b5a37b23d1c6c10d7e2e7c5cd8593172d1b865b48b7b174617f634d82210dc115763678d6b048503f6340800506521e94476929b023a15ac6aa867f0c6a19d4311848d064e085c10d87e9009202b408180fd0aba4f5c46140fd8f4a00142b58d550652047424688ed0fd23e3c3d280050ad6355419386230c6a085c02480fd019a086c36d8075091605ac1e88f791f063d142fe814d0f451fa636086bf0c6a188c19394cd04351f263e4845f000a1b0435f87e911d620bc60e8df5173e38040eb811311424cec2368dce905f305c22f81d70c92377441786650d3254445d1482f8d9a28548fd824502262e4a3f4c6c10d861afc6118ba51c0637e40eb86490226166c97682448f97198c33891f88f93001436186bf0d8a34745fb8d170c921ee44758d1a8f73117c214887f08da34323d2c11d08be0ca400286c10d861afc36288f111d61ee43d28d1d1a2e344c68c8d1b1142192434c85990fb61b2c52c88ce8f4b001408e845f065223c447587b90d821b0c35f81d70f4a4a241108e031bea37fc700824111421f6c4af8a7b119d1e9636086c30d7e326464d8c9d193e1e9464b47b98d821b0c35f86c517ee30746118c19183e30843d2c699114253e43378d588f473e0c7a28f7f1b263e5a3d0c11d0ed71234194411d800a15ac6aa8329091605ac24887a1023a0c541868283057a1e8c13389b9009219d431188950ed61dc478a84c7093603c493547a3800a15ac6aa848b065212443d0811d061a012415d83150e961b0436180fd27d603341bb88210ff21bf444a94e307f51e862458329092200142b58d5508021e840b7889506291e8620083f9107e0ca42458491000a15ac6aa86bf0c6a1b1431182710432010407e801f079e1e4615d8a808e3b119c6e4411d841e04722b5c48b1b3e122c4a88067059e0ca42458005082e147c23684910e3a1e442b594ed1b521e842898dab1bb51e8644a8401041e539a2b5c67f0cea15942b1856b008e05ec05947918e961c8441388eb0ee615ac3e5471d808205bca6d889508011c2e026872b18f91b76048940e8c631fac3f4870889fb0aec216448b89fa))) (q (ReplayFast.packedGroup 6 0x3e43e1893c9e833d04621503f86fe3f8281ec1e308c2091281dc65d03860152218c287050610c268bc4651a2d40e6a658816a06f06c405f5035853e0cf2819c2db066540be2278c329863113c618502da0da310a64ec09303ee3272814ce13239e38527dcc5c91f71409e43892688c0f1ac4303502382624f1a810c7bb07560d1a80ec4cf0b1613da035c06b0599406639587291e29405e02481caa02b168489249fd93fa257c11f501387260602808c377201f0c8c935500d852a0e8c1a3500b9a1a0cf2804d0090b56164c74650099ce2166473b5005a93a0602800c69923f13ff62c68e629a371a6468d4ff7830e062c0918ff580c600a27f8c0e3094629127bcce791ef23a127f6c0291a1a048c0c04fe9a7a2157a7f2c55527b93f8623081e30dcd3f762e583de9fb3282c52a4fd58b7204927b7cf6f04853f460478d0d030d3f3637880289f9717340c3493d8a5616e42b143b7831e0edc49e81b49f932f7c14a8bdc85271c7c1494fc7a93e03fa7b6c5471eda22fa02ac4bf23e2527ca5c80549f8b162c9ea4fc19b8a3dd27dfd2370ac13ef608a80be9f7718ac3484fb981f2062a7dac5b50dad3ece2e883de9f63196436b45678436085c21782c50acd3ebe9c28a189f5b1a643664fa988a6328a7d3c44f08a233127d2c5210a993e8e2278cc49f3f1e7467b4f9b88ce38e27ccc295062936ce1be8db29f2b02b48f24f9181b60cf27c5c5a125153e260cf84009f0b16448ea4f83821e23da7bfc395068d2e863268ba093a312744e84f7b937a25f49c14f7989463a5a7bbc9c309113dd6446847711b53abe26c8eae9ee70aec1864f718fda20da7b7d1fd02b137d61c78df49ec30e3c7b04f6d8942211c3f14f6b8942151a7b3c8a11cd93d962918ab49cb311942308e589ec30aec68a4dc792de371c1de4b6982520af41cc8b69123a0dd27afc90712e921b643687bf11853d7615d839906e13d6e2df91ec80e713840394f598a460824339860f25d53d5e73384651d3d3d561f5914a9ea71a142c34f5185720b32788c6eb1e211ee638186ff093e1ee27a7c587104a16027a6c4a31ce93d260f6842e9e8f10bc213888b07993d1652088d09e87014c9d94f418946311a79fc04f05513cf6a0a846708313cee14d84009e7316fc99b4f37833e3cd614a84009e6753941fd4f3183320f32797c88f111646e26ffcdff01320c52795c64d17424c2c1934f298a1247c42634f2789ba1e2a2a7c281050a0cf22a5c54b0cc2153a792c129057a0dd2791c2950679181e43886069e430a54a204f1f8a0e4bf278ec39709213c6639682a89e2f1e1c3e24f118dea1f126fcc3911bf13c3e08985729e1b018c057431f8e620cd418f4f0b85763c26213842f03e20f32783c33508013c0e397804d19293c0637786fd0f893bfe1c884909dfb04c450f4efb8b1a530a102c467040904ae09581889df31cc41544ed592b2504a766c4e10b0d3b1636084d90f153b0e3f685849d5f2e6c2c28ea9827a00a272dc68d0b0137fe6ff83149ca338ec0418bac9c070a7c1a34e018f561c226ffd39d016137e623684909bef0de475783769beb0a54a084def8b1a3aea6f6c51b274614626eac23f0212161a6e7c8a128a1373639594609b6f13640924dad80ce02ca6d5c59f094647843654da98b06161c26c85e09b471ca46d0d50528ca1f126cfc2bb2871181e83b864f0c0d36762cf94509b270a041fc4bcd8b3e2f326bcc59f2425356e16280729a3b1f2c4664d1ba50a4684a4c4d19a3e208525c6c37f07062e3268bc4611c9122f645e8d408cab19542dd897e840b076c1028f11128a19c452089b49a2b0a541864d13893a17ac31e4d0d81de03d40144d0786aa0d4446d4c9f89c2175a64ec129058a307a1a5c34b069210ba64dc6210c5e085a64cc62727b5325e56982cc98fb07ac0394c7589ba4f12611c287050610b2610c62d0bda0f342164c1f89ba01ca60ec51d0a2e30663928c949823018c02080b297ab16a42d2858f17a92ad62f1869d13cd2ace5598ab500512fde20886e8894b16843cd84a50a8d2e963ed88d124a651da5d1c1ed277d2e7623b888d03da27e241fc40107f220fc1e74b9b826e474a5ccc131172f16fc9a44b918caa16ec36b4b8783ea11d412c4b858fb6163c40a4b838b821b5c31286290b021a341294b7b8d3a51225bcc6fb05060a1438087f906e52da61cc91e6931f0ba44c74b638d36509a5a7c1db238d2bd6321945695e7078c99d49718c8625c24b6c64312d92b4e1418ec4871b118c1c64ac38086536a560c2ed2a392afe34a9302956307bca8f49098bce2422294c4990a5124ee24c893a9273126449c44d7892e135a44cc6c311312a164508a34950707a4a6941f980ca07e2082c0cd02092a060fa939494cb19149c04a5d8c821a5499143278c9a0c9a155c3f7055517fe32785fe94b31f6ca5888ce945322842328d58943f16142c184e12949283636485ab13eb286c52788188f1717a43c549cb8b26133c2b849a3815a287a4cac5230d4629924c1c5a70a9e1c74a0d491190fe2332485c25d03d2086c57f925e913317ac24e865f110a18f241ad0550902120c881482f873a124240dc0a70ee51fa643f94f48fc719343548f148f93127c24e85c102621602370c5c90dc11ee645986908f4b228459e47a3860e0a9a16ad06505aa) (q (ReplayFast.packedGroup 6 0x65c11755678fb6550a672c6950d2e1a6c672532d84424cb4367556583720b343a5851a87cf476430683e6aac7088496c556185020a0c1864ee58d4a1a9c77243e784420f9c196412b8b7e04aaaafc69b065a1d4450b86ceaabb1a8ca22455d84421572aadc2670152084aa22c5230b1a1e74a2286cea3a354dc8e1d4d502b10eee8e191d0862f48e44c883170dc60eea151cf1906860a8aaacc65f2aaf086c10b8063008603427e6c2811f9a0aa2aaac0452aa71c9c15455518bde17a40e7546b83d2097ca354d198ca6070c68c554f83d251baaa6c1e915fe094c0c4822b24bd3cfe1fb8f3eaa97552c1b1833caa97013c78c8363068555262cd8f0eaa8f49ac5d0526d8c1a186c27c51838ca649b202ac64f00a9452e8a5914107c2460a8a5c3d307b2452a76bc59b1dad551630e8a6eaa870824520857490eb1a0c43a5541806a08dc073553f817a03aaa9ed139228e0b7489851d1a1d643bc17990f2a387470c17491d0a387470c88553f785724fdaa9dc87f083554e60f4825f23c54c0e10491fb2605487e2d9921eaa6f1a5c2d386ce8c13292c52982091e261b3c36886610c1215c29efc6b90d2e4f7aa9ac1970391549ea4f80fb13714c8e2f485ed10e919563b880ad0ca94c1e2d69322a4ff04b41c9825b030a1ef40f98d0c8adb183c2b689e6a4a7223446d45758aee15d430c935e970704bc5c182650cf219f42c091db8c72094a469c59b260e2854a9391da8af30914121861b0c3a19bc338857924a6234a4fec5230b22044c35280e3044208fc4fe895712b626f449a927ea1cb07a41308258a1ab43941f690d4a4e749cc115890aaa67099c5d155318d361b32a8bc4652a2d54be04292ae9bab074c31c8dd49d5b04f4756552d83da22246115215810a1d6c90a436fa39e4cdc1b6836f085d3f068498fc0aa531da43b19092aa2f29048fd9516a70339b43ed8e68a60f08248fd9380a3b71b3c36886612a513c3e34c86ce9a2f166c63ad307142a3c3a433c8670ca2476a04cc09918e922f668b88bc970709945c154598c8251629e2c64127892dee3218b7a9823057c6084ab184562ac29a6c6b126994876325921ca76f052c9db4a298d3228a2158c1990561529e0f794a6a7eb1aec9fa53ff8c864ffa97dc64525f54a8e2c592a29daf16c42d68ed6aa57218c836551b87021d6c0ad84f902124e4626686192722161a7c1c10b1f05542634c86491432445450b897d117e52941f79284a87311943ed94e6a6e7078ca1c4da58b36546c6d24e5588c2119472a4f0f8226166ca8486d10cca1984304824326e63c3aa94c60d13f9549e33286ce93fb044c4fe8574935b044c2cd95090d9e117c50a88db23f608243e889acaa4716c4a66d35b29994a5694a84f8aa3f067c486551da9fe011c264872f113923f623288fcaa37166c9835517848609143388616aa2316b4a7d55098b361b3c9838a14aa0f20c4413856089b71d8c26d8514a6331fd42c34a618b36044c3238a2b099e285498c820914c146b68d686d094df29bc4df54e7a3f6290446788d10ce21de2a72c7d127ad536e23289bf138e29445208f1328ba185aa6cc75b1419534e1a18f190679533650a86ce9ad735ac36754c5857e0c4aa5bd1a1040552c63948874a94b0f9445f54978fee4f5aa32c43709113f667ec884ea8c3234430c8a58a5eb1dbc97a54579142233aa1ec945222a47ec50c943c9d7701d49624ead8a563b32753cea71d763ab2753c5ab1d4d512632d889ca88316e40c246dd87321b72a12c0812849500e2d894028ea73c4c3a9943da932199450e47cb8c92075c233887f284e1f2c33291bea87321fc8df54378ca241ea68dc6491a3550d60439210a84b10ec10354239092212c4f55307841247ec08982450486186c98354218c923eb2a0cc88d08ee10c47e05411815a5042a0bc71d0a95504e08a87df017d36de2df8db6a8231974a498218a81f14bc06c53ef8bd650829f5c5b10da13d167a28a14a7cf15942b0852b0bbd13f60f684fca7bb02549194d93850e364a9edc09723c947ae3aa91eaa7af04c49eac5b927a314ac2c153c78f86230a4e9c94313a54f1634a85f4a77317bc2f683ce9f7714ac7dd8586a7670ce410c4c7d857a31f29d6c39f03094e9e03a8218a74b14aca12524b8d82492a9d1c4c30c014e761f88346a5df16b404192eea72b044c9d34ea9826e3aa2372c37106ee0b1c37253498fa220524d6d3491359273e4e78a30a7270a849c2c7c1068d26b62cd93a492df26b44b7538182264e029c1ca71085d4e069d293498c3615da99dc08509f14cde29585b327cd4c8e041815aa633256c8fd89fb142a53142b953158a464c0e08993aca047136481152518d6649427d7c5931f5e53f275dc5ab1d75476634d91d906594bf61628c7c9d4f166475352ed89be18f294ec7db27264baa6f7c5a51bdd4a2e3aa8810a4f7079c0dd8214a4d31f6c665523f835617e2918c7c301f24032909c015004a07228ffc2370a9547f60d593d2a3f314ec55a51eba53a20427b9c3991ee53aee2c98ebaa3cf1cac64a51e1874620d28e3c30d236306648cfc04f039d41361cc904ca123113c70c5065938e3c4ca7d50558b561b42826c4771069412e18992e9061941260f6847ca08f133ca7d8a1504124eaa822d3ef138d410e2328cc6a083113c70d493d8d66) (ReplayFast.packedGroup 6 0x57f254ed4fd0d9e2a742c485990db62a7ab2bc58d27be28547874ab38d361a54559565583d22262b29c5d30db52d76267859312f6081c27b871108864d025abc49b16ae4dfc5af4b5589362d749bf8b549567126c00b802700460074559937f1575594624d8017004e0c9c3f1964f90d60722b23c8892c8d593632888891a2558863289620ac9721acb0e56498ca61802b0ec6532c39591e35f86571a2555561859554ac8b098caf7564391121b140fa8d12ac83067c6ab54b5844252d49fc563f8d0e1a0431e497b8c8e25eab1ec09f031558ee3588f149c031ed47004a119422261a4cac4cf09462652827c147209d4a6626784a30a46407494c857293df27bc2a45263838a498a426c84d28b158e6324948cac6f0e741428283025a11c41b85635a8b62272afec1e92bf9275e0ed89d6ac671f6cacc56318b321f6ca6d562f84a61a3483f562d83b658b2940c4892502493ab16c0830c9610e47bbcf77040d49e61c1846328c249e2b15c8e91bc958a609f93ccabdb0b4c8b9485d90ba57b2b13d23f2bd63f6638d8fd8ac4b1b548bc5623a4d6576ab10c86b0c09587ead8889cac3b0714302561b833e35c2500d5f7140158660e295daa82b078ca0a953aac2f076c32486d1142a28644cd911508320f6ca2556138b3a584ab0ac86b1741518652082090fb61674a304f298b223ca2b09c4650af158464f6854cac1f07a409682528af31f6c2ba81130af14d9e0fa888926cd583621f81af2509485e32592168fcf18dc44187e6a7ef296c9fb490588722412858c4a3216125764ae8b7aa1fb038c43f93fd03c6119c4ab89590ea2267419683db07c610623dbc6b30f6d43a687e82ed21d144ceb06913b05b244cab06c2d305ca4562b05d07d20ea0b448355255a4aa4442b04c6f7111e0f342155607819246729dfc267277d0ba68af82e922ad48160439204a547128c95154258c922d3a9f7c64903b65092117c023004e08bc9f75605810e06ac4b854638442518ab01d1a1289548ee3298f14928300f44a04317831e0c5a52ad23914a90c0e181923a8f4701143d15601808e500251bc761146e0232affc4e5016157f605391c0a8cb0df4a3255fb84ca57baafcd3cf148d50ae21f942aabef1194a73457592be29ec4ad89fb02261f6c2ba55f58fa22342af9c46529ce49e2af8c60b040d578eaf18b7a95032a04347937aabdf04b45c3547188c210e4a3843ad875a029c0c054dba9b6506a832d065091157b64559360a6bf4d7c4e555eb835617daaf4c4652511579e32d85169e8b3d144c940c3817a030cae955e580b2076410155e393fe08247e2549f825a049ca4f91f1030157861d3940584c6124291fc6a1247d3ca60718f29125e5012aefc1c700a957763288f14abb721aca1b55d986f61242aebc0b1020d03fe00c80feabab12849cc55d38d4206ac11c55d1910a2e3aae7c59726853e1635280e31f09573693590769453088451453e5aa6e169c9f255cba3f64fe2ae4c19f27693eee3598fbaab8f197c93955c5814208628c1c86b2305570e0cf9266ab83117ca8655bfa8b61dcaadec0752769470e8e186ceab77029c10c55b9894645ea7bbd1151eed56de32d92b2ab6b1a3433e85c9097603dc2af53cb8d661f0c9e555b38cb61472ac3c1e92b0d3cfe3988f3eab6318f4282821aab5f0a1c1418426ab5b1c843e249f5870650ec2d889f4ab5711ec09f88db0d161a3c2c3863904b50b2e165889ca80f038ca038a3ca3c702b48f155a983ce06ec6b84901888606ac0438900a5434a8436655a7828a080aad2c2211fc1568e2f683cc8acf07b42b355a183d2094a850d0a1028a417231ac6c30c69567e0f591dcab3b0a0c1428374ab37192ca2553218cb209a45d147478e8e516c285865109910fa63b9888907d143560f4821b1216059c9904f55845a094a1f7d0d507de3d5289fc3ed227d273e1ee914a896700bc38784f10be612cc4e7876089cf1f6c2ce88a109ce292caccc20914824bacacbc61911955656444842aab271924214559183da10aa7dac6ab1f69563e2d286ceab1b355c9698043039d562e1a98258aab3556412c5589852a064c18753d18b6a4f42ac3c2610cb24394aab8254a9b7550c50a535d937e536c4aa8a410c164d72ac2c1eb012e478a3d9c7b30e113ebe32384cf1f5d3cae35491f11e55560e15087c10682560607980fb005155fe0fa8e04a9871634a6193df1429381612a8e0504b5502624a9408856717ac2f686850d0e0aca868d57f219a0f94868557f87c60fbc88d52458e364912abed52911b549162f98941248a2152abdc6f50ee545063dd856093e706e4166806f0c790a464f98290a1c3006400880b2a1a7434c1f583ed07b24382869d0d307b60fbc8a050d3a1a60f7486c557980320044057498588a637923bbc8010eed24ae4958984862f101c18b557785a60a42abac1f524a61a3c12d544b8872512aab9c1e30489493e325924ea8cf11c4a33557188ce4ab29a2c1e90436242c0b493158456094a81dc13f04ee2e1a79ec2350a9924064808b7a9e5308248fd822126292e0e2e08b8293a302a432e86af096e52842e4903b0a2e06f44e880f126892e961098f2907bd274e43f8f3c896b163c5d241b7836e274c25a41b5831e06d2ab7d56d1bda1782ab6c65b0cae1782ab5c5310b0d4a762c7929caad3)))) (q (q (ReplayFast.packedGroup 6 0x53dc0ff88d108c62c1cb21865b208e2c520abcb1d0b1a2c3c254815711d61e92254c7db11e22cd2249c87f0d7219240ed84390d9651448d38a1514322884334899b222a2724504841b2896122426784d5206600bc16d831a83ff163434b860b0c321b2c9d892ea81cf056458d801d09522b3c58e86f9166a050c07388dd1679039e3ce858d0d2e148c3679445142e26f42a3803911ca2c3c07387d10faa1f640ff8221155907fe2c685230d2e1b3c50b89bd0a8e25f450a91fb14fa1b0c24991b5160e19fc7ba8a99113e075cb2b88bf047e17942f3871b022e3ef2073c79d0b1a182440885230d2e1b3c50b89bd0a8e1c44a228039142a08249d584d328ee045440a904706fe1d8451881ff08a6039a37ccb35163a2b3c37c858d0d2e1b3c50a8b0f28722d1244cc0a923c91be65a28b1d045e23ac59e44a9959e2c740ac801d0df223c425447a185e60bb483344a9aca62c6c58a8b0f0d2e191c77d8a15143229049529115073e23845a287df0fba509c58387a11532197c2548aac8f4311943238a7d0ff6124c0eb8d1d10f22d7403a808725ea2b8a37cd6530df11bfea7d95f714291be658d8b150c6b191c7e28209229500760ac8b1d151a18d400e86f911c22d1237cc59b159e31d423288f1161d055e34b852329ee56644658a150c161b2a0a0ca21126e055a00ecb1d151a00740898ace803b1e8444c86c70bba00740118141163a2a342cd86ff0df229b446e87f9218a1f6c56e8a6116a529b63638ad516a2298613a96648f431b1c2ee801d0046050458e8a8d0b361e8244cc6c70bba00740118141163a2a342cd88eb0f431bc437f87c516362cf45678b3502261e74861463582b218d2370c711268118d631a8b3d11ce2c74546859b0d8e126c00b849d003a177459a86e111322c5450d865b0a2e145452787550ee202bc5719655070249d45a246358d8e2c7424d8017093a007431a85dd16362cd4370822f162a2d1432d85170a2a59543b880ae8c6b23c431a46db8cb6146a31acb0f07eb114c556422f8d2e29b20e8c87f0c6905660e88b1d151a166c36d86e1162a226450c911502b22a64324822f159e044c0eb932f155908be324865b09361274b218b0703b64fbc57187710a3601d4101819f2cde2c940d58aac82b32c740e88a8d0db62cd43708b150b36226450a820923f6196c24d815926fe1acc592822f168a1f6c9ca946129b62b3c22f810903d2590c12c8b0704be118c587422f8d8e2acc46286c3110a595445489ad045d05665568b3d07ea056459247578fb621fc46541598b36226459e87a115c60e0450d8a4f144224dc3ab8453046e2c3c0ae815900ea044ca9c8ace8eaf2cf455f845311762c3c3ab881487eb126cb3781c507e9226624d941b164a4dfc7878b3c8dc31b1c59a8b1d151a13942ef889915321b8450a95108dc3133c2cd820914c215dca8787db0eae19845a28b0f0dc22a72530ca410412197c0848113159e5954b21946b168a2c1cb398b0e91331394546859b002e00740fd80832bad1b6e0e886db162a2e8c55646e18dc228540898a612a2e074c44c8b448dc3166c24d95490dc11b6e2e386da97472a343638017004e007427288f1161e2e8c54c964f016209dc04181cb164a06ac82b4ba38d3628ac50a8a410cbe12a254ed655159d12a647088e7168a2cf45148a85159e590c58343f588aa2bf20e8c49b17460fd40e88a99163a005c37f80270df22cd42cc875709522c542e48aad2c9e072c59281ab21ce23943fc44a989522ab2370d41b167a4dfc59244a9963a0fd459a87570b32074454c864914fa050c29b84930d362a74b278609142a285c592820923be06ac91f95eb11d61c6c2548b3d10921b823abc7db2cf11b862cc89cb0cde14942938a3d01d622ec48f88110eae289a1fac1d115322c7458783f5155a593c59286e1264a110c21f8ae315fa114c59e923115dd1b865568b0f09361b8459a8ba3a2822bba370c1d7159e590c32d8b150b264b9c50a8a410412187431a8b4511ba114c59e46358fb64d7a1facb07155a074454c843903b6593c9928b2483a31b1c58e86e1162a133c3238593155a2acc1fa8b0f0d9628548fd8209148218d458391bb159e59545a28a852ce62cf40e88b348c6b19fc0b5844f15f90fd658e865f0dfe17ac24e86f904ce59d4201867f0c6a2e8c5a2846d07ea1fec3ed87f91f2d59d63638ab3155a1b845838b1d162a59d4b3cc8e5168959de22f93f8aceb191c2c986cb142a47ec9fe954f159d59ce2318a58a5271d6c9495671a512075cb38564f8936005c01386510d5e3c54b27966eace31204992566f8d5e1a0a6b5d1bb0b3235aab36c439264959ae0d5944a953b264c54e56698d56157ab33ca8106da0962b2dc0db2ba508be1178adc8c031ac424d8017004e596c300550d88da5432b32c59127d9598e22f8efea8db09740f4946cacc309740f49260acb7596c78a546d88f651b2b2fc25d28d959763ad84f4acb721c40e4422f915208ba8a0c5cd01f24502b2cc25d2bdd3f761328fdcaaeb11e4aba4dab8c8236aa8a5ca151df544fe8a5913f07ca452a3d0c0ad0ee21e829e1d3c327f10fd613388f10cbe1c0c01386f90de239140f688891aae10ac93083cd07ea57f63b9889c95672acc55b86a70d422d52559c699156547de13291f6932b1f6c4ca4a9f84ba) (q (ReplayFast.packedGroup 6 0x1a1c33b8ff3118622ec1c88cd2831f00c47ce811d00c60c1c0b38ac31ef904760188f9d060e18b4310818f1e7e04740188f9d060e063c79f8ff31fae011414086890d0e1a142f585e90bde19dc19a833701b2230c7f5802907ca22ec033863f1f6e3fac7968fd700623e74342862d0c5e19dc7ef85650a8a38c41f8842d1fa6101c727418f9e963f5c0188f9d008a0c1c14086890d0a17ac2f485ef0c5a18bc7b1874f066a0cdc79680d91fd602f401a82370052015c0338fb704f61b8c77c83f3085a3f4c203818f18fe2a8c47f82e1123e3f9c07694ff0a8a3f7a371cfeb0d0e17a433b8ff3118622ec6458cf305c217cc371474f80623e7431686210e331e8c0c886d98e62227231fcf430f9e14242b145d9808e479a1a8c0bd2a810cbe27280b6851320ac41182b281431c84414877280771d1419740378bd23d3a018cfd7051200ec7db83e106a23f3c24382e5006200dc4b38963134e262c0508384865f17b42f58721281502867be8fcf060a02847a543058286051c0a4814d1e5a3c147f1804100ce0c1448b40a186d23f3c24382830bda17bc7ed80a103f611142018405079e3f4a050cfcf090e17a44dc833d1fea41547828f6303fa113201bc3511f9e0b941f0828b051a00dc38c8fea80630d447e782e5090e0f847f38713051a258c4c580310c7e3faa018c03700623df201bc5e9007e00dc7ef870b1e5900c601d8fb700623c1403383511f9e0b941f08fe70e260a344b58a0f148625a449182830bd617a42f780a1008e1b6428491e70e1600a47f185371e5a02ec0a980ea814300ec7db80311e0a019c1a88fcf05ca0f847f38713051a25a4491848705060a242f585e90bde3f7c2ec8f2d067a0cbc4dc80a1041e50440148f630eba02ec90545d980763edc1418ff5008205bc82b8f630e9e13942758fe30aae17623a7c3511f9e0b941f08713051a25a44ea803b1f6e0a0c2f685eb131e25047f78ff30e9e5032018cfe706a23f3c17282890bd201d418a8d5500620cf4278870b1fbd0d461a8848f1ef90d4601d8fb706a23f6c24086890d0e18bc1a9825b1e9618ac34283550b0e3fbc3168d071cc634c49c08113073e2eca7f2cfdb090218b43178fd30856101471c4f4f89ca13c42798fdf1fca3f8a018c03107c20b941458969123200ec7db898f1e9e3fbc1b68f4a9e9f01640a4808a8ebb14dc29f85451fc63fac0bd86d5105a178236cc0470bd24cfc26485370e563fac40586d90eb91766342862b0daa17647a785e0877318b4310889c80770f8401d84071fa617b420185ef079d00ee169803b12c248e44c88967134e111c24383b91f9d42b60e590ab841e3df283cc0432aa11c7e34285e90cee1c7a7f4c145029e3d2c1ab8fce8e3f3fa4262403b80760b4c2f4871f0e323f7c7f5870b2a423cb201dd577005600c401d8f051ec641d682b8f7c9b2353fc78246e39fce53fc7ef43b9855a17b42f7862d0c5e36442178fdb079e10247e992270dc60ee26c8c35706b23d2c6c88fee9feb01042f585ef01923fd282bc5e90bde083c0e550558bd217bc80b5047ab96285218bc31712253b462d685b11da14086321925c92ff1974056897e9d9f3b3c2d485a517953b3e5e385b11d9d132e24484cb119d14f685690af0a7a42aa4e7c9cf227d0fbe1f783e307c20f9486c48f98332072a3afc109260d1c36386873911f24d643af461588ca4d7201ec03d248915b630a856c9fc31a6c9964fc58c964bba2bac6410ae931f604a8c7c875b099c1d64fbd8c8a57aa795c64d1e5504ae049812a9b571a5c6d54c218bde30827cdc645247d250638d89409dcb1a6c77247c98f9200721d4c33b0751219e35788669f2f1f74a094f598d664d926fbd59d1bed3cbe325934c9bff16749ca4dfd8d723d626e5c00f1bfd260e34b898293a7078c4e947b98bd61ee2610c62f1841347634e8dca98eb03e48104c338c8e41525ebc64925092e8e2328f9a96bb11b428f4b538d364f0a58ec5a723a12c561c18fe1091219944e38f1328752b768dc8f2f036f0b1c21740e9986606ac655408d83fa0232005c71b0be603a400581b695ab1abc9d142e385c62b548e282f305e241e256ac2e320ea455c17a915e85c72b5417182db05ba4222171cad520fa0b8c8b94ad585b20b8416f908095672254174c2e9156654f416c82e122790ba656a82e905ca0bb48ad4ad5a26244bc179913495670b4416b95ec953b16345eb4a7d924a246a536c3871bfa489a530c4e509c5157634d855c8fb31fdcad547d5814e4ed23d2c7f703d211ec09f95ab04b618dc98d476181f21eec2e69141106e53fc0c24711817a045c91646f98c8e10a22f3c65f04be4eba2f2c6a101c206c411c4579834223fa2bac1ab264d12a60f4965e892718649b743f58b3a15e20ffc221048505662ce857481cf10e493c401d803a039c59688f3161d039e0ac88e901cd056600e8b2c82af195c8fb401d803a2d140ab88e5161d055e46e80e787ea2cf200ecb1d02b200740738b1b0d2e055c0ff87db166a594c58a94fd142a290424995ef160e118c9dd88e71679124e34b81ff0fb62cd4b298b1529fa285c096839f0fa211fc2c6852302861b1c35c825d15322ab42548493160e590c23a957f11ce194410f87a5156a2c92254c45f08c60de458382bb2c862b8c3288901164907fe2c686970a46) (ReplayFast.packedGroup 6 0xf40808fdf0be6002c0468fcf05021a1c34285ed0bd617a4315862f0cee18844618c631bca086464d825f04ce0a541508ff51a962eec6d88f4b02260e047758ef30c62161a080c0311f3a04741f98ff300160f440468fcf0bda17a42f78f430e1614dc2aa8feb1fc61c5440687a7147e26941e78403088a0bcc1788d911fcd00f67eb85e90c5a18840fe8f05007a3f7ca7f889c807b3df400581fd1e0a05bc0fd8ff300623e74025811d011a3f3c34385e90cee17cc01e88c31bca0a540578db100ce0b647db403d811a3f3c0188f9d0502002c0fe8f051fea3d2c7be816f0bd217cc5dd814d1fc607ec08e83d10676155c08084e500790ace7f9800b00623e7445d8feb067617a43858fdf0be617a46ef418f823a0ff47e98fd7011a3f3c316862f1efa063c24688951fb610ac7f3840505e635ca0c7cfd31fae04740188f9d0c5a18bc14a83091fb610ac2028dc882a73f4c7eb862d0c5e3f6c21584051c8d015e0d58c4c80170acc0188f9d00ae01140c7808d1f9e3cb408e83d1050217b42f585e90bde18b43178fd7056e0d0c150830729fe00ec7ef803905fa0b647db874b0a3e2d747008773085637dc24884e50a260fcc1f882a31fc63fcc7b181fb02a614fc11b800a85fb0acc79682fd00623e7402b804520e90c1e0188f9d00ae01142f485ef215a02347e78fd71fce0bcc1598f2d05fb26ac7b142b7811a3f3c0188f9d032235541798fe68567015c796811d00623e743168621052a0bfc18582b31ec608dc5128fb71fae18b43178fd3085a101c64842b380623e7431686210a85015e0c7808d1f9e3cb408e80311f3a18bc3108f05029e015c14a829b05fa0acc9df8b92856717a42f781ca80af3cb4782802d011a3f3c0a7818f08fe04740188f9d0c5a188415983431fae0bf41fb83f11fe63f4c44e80311f3a0a841e8828100763fbc15b8fb70e9600c47ce8281011a3f3c178883b0bda17ac700877309ca0c1c48989a10116111c02b84031d7d0c1e4c88a490116246497942fd9e0a02347e78fd705e23cb408e80311f3a18bc3108f63043208dc0fe8fc8856f02347e782b7247240ca15bc05b011a3f3c17883d100623e7448989a10112111c0fe8407060e3d8a159c08d1f9e35541788fd6831f02347e7811d00623e740c7829f1bae06d62438fd6831f17a42f7818f039606d2155cfd71fa602347e7862d0c5e3edc21682d9080e35d2151c1651e1906d60c7808d1f9e3cb408e80311f3a0a0434486850bd617bc7b182371fae121c6eb8be7052a07f46418f051efa0b647db8067005202bc0b280d8831f3cb40c78f63046e02347e7811d00623e742f4862f0c423f5c10c84871bae333414a8c8305e63f9ca7f8fdf0be622547f9418fa15600c47ce811d011a3f3c7eb84871bae0a5478282f11af904762f685ef0c5a18bc1e68fd3023a3f6c7eb842b07a61014703411d8bda17bc1e6811d031e3f5c7968fd3011a00c47ce862d0c5e0f4c21681b51e0a011417f82a2831f3f4c0188f9d0c5a18bc02582b71fae10b41e9818f0602554a0c7c08d1f9e121c0188f9d00960bf4159411d8bda17bc1e68fd3023a17b42f783cd1fa60aac7968fd7056e3c140188f9d009602347e782f1062e554c0c74317811a3f3c24382b700623e7417e83011f6e101c7048309891a3df217ecf05011a3f3c0188f9d289e3fac7f3880b006e0b7c7108e2d1b7e23b414c93231c5e22ec7f942df8bd218ac310851b0a3a15547a142b7811a3f3c0188f9d289e3fac02595551fce202c7eb848705e60acc17f8fb70e76101c53642b380623e7477c83b8855717b42f783cd1fa602340188f9d01b60aac782804505460bfc7db8fd7080e0f4c83c8f63046e3282155c5ed0bde0f347e9811d036b01d40188f9d0c5e18847eb81b51ec6086411b81fd17c106d62f485ef233d063e7f3807500623e743158621246e3f7c28d84f11acd04761e98fd6811b00c47ce85ed0bde0474782808d066a3cb40c782fd07420e8c14a8fb71fae0f346108fd31fca0f4c2038fe9174d063e0188f9d011a0cdc7f586870cee063c7f988c31176362c0188f9d011a0cdc7eb811d1e0a0a0416f82f71f6e3f9c3a5872706aa0aca0c7cfd7023a3c140188f9d011a0cd4796802d0c5e188479f8f6304320f8c11b81fd17c23f241f982df1fa63edc0da835312863d2c490814506a1023608e8f0500623e743178621031e0aac7b1808d063e3cb411b8fd7043207f45ef408d823a3c140188f9d031e0aac7b1802f059e0bf41848fb71fae3f9c02d873b062e3f7c278808d122648e415b8403080e24fc7e9431780b600c47ce82ab1ec600bc2f487cf25e213941e883f3011a0c5c7e9418f80623e7431686211fe6063c144830911390c1e1f88fd2851300c47ce804f0c5a188415387271139063e7eb811d1e0a3d8c01780311f3a17a4317862103fa08640c782cf05fa0c247db8fe700b61cec38784b31fbe1f3c2728a36831f047478281fd00623e7414086870d0a17a4315862d24123f7c2f98c0d05be0bdc7db8fe70e4e0d4c3a583551a0e0a247f7858718ca31843ed8c5c823b00c47ce862d0c421c6408e80311f3a0114183818f06ae3f6c7b182811fea3cb47eb862d0c5e08dc31f8ef907e63f4c2158405195918fe08e80311f3a063c1ab8fdb1fae12047b182811fea3cb411b83371fd6))) (q (q (ReplayFast.packedGroup 6 0x11403942e3a53e28fc0ba839f04c604bc2e18b83104e2074a518a3909c2137c23a82cd031e35d46b28c091906365452a9480831f0ba417180451e3105d651f929f02ea2f141cf818f04c604bc38285c3170606145ef87ed274a160c9388a390cf218942708895295607341f78b5d12020a1468680d692030cfc6e18d55182a323c6df89011b812f7e0259552831f098c0bc816f12e655541a387ed025e375caaa85c30b0619e43458895118637941f7818e978b1dbc0ba4ba7850e0a04869417582ea28fa5c5cfa91c392d766528c291c4638a471091fd1c4d05d62e1817502f23dc20bac5c316ba05d47b84b5d825e170c9d64aa38b3e53ea536c1890082061a52aca55087e10cc6024a559aea10d46044073825e061407a8d0d294e01ca2a0c5410a7929263f694a2948719249504a3f8fda04bc2e1858314721a348ed4a379ada359c2cf8d68800f001c1b84a339bc2305c6e4947d19251c1624f8704944b19e433e80d88c6318c41b94a0f893a127c2bf801c908b1a748104705893a283c00e46318fda00743184015802a00940e58d928d731ae47b243c58e0a222c01483c51089283e2e1858093ab005401281ce93574f3c12b49a983da4b6c15d8f47085e066464c49a7827e00724c8c4710ef1263e444842e92e7083c02181c885c301ac1b942d385a643a487c42d385c2446416990f285c30b5c17090ee92d701d4a684969842e079c41f49678b6250748d54943a72213e24a0c6ab1f6124fe44681f52cce10ba48bc5b110310f4e00f94e882ab0f4c0aa8917063224620aac15507a725041e9893f07c20f948768f3f22252506888925507b60f748668f3f223524fe88883e32195246648c90ef07d6433248cc3e107c6431a48bc91707da0f948774917a2360f8487a48918d664f1a0aac87521a24834009815490eb013c79886ef055121ce133809b0425215e0f593da90ab1abcaee482b8b921f0c2b048298f861acc9f342eb90520bac178913c905345cc173914690474ed40b78d708f8f075c4c9932f23b228640a2942e8f4f195c36b477984be07a4aac92d48ebb34146b9875d1902088484b88e51b191d7664084531af91d3e346867d01ee16e4097855f008e060a3a6c11f11f6249a3a0c5a525ed1cfe05592c48e77118ca2947298e524ed20a0c14128351ca610981e904e91c8e2f988be8e334dbc94188108dc74fdc216463f839a23e41fd43d7a2da45c41eb917e8c5f0984310c1e91ae105561f98ef8829b18840a6815520a5188682e814b217117ae42b88448aaf1acc2b145558ca218f22a1c6af2575146e43990768967170499c4037868200da246c3ef1e62273a223c283050a0dca222c00f26ed10463dd840781f2158a16fcf3f05bd0c5e008935485130a2418b88e51c1d0c5e18b84550512239465b43b98b5650d21d4c7470ee50d5644888be86a34e1c50c433b8e4a1c8c78a431f91c63a7218bc28911522394735430984ce07b4930428991520a2470e82891f510c1e92f82148513114414443058e120b1c78443018e9a138a17ec4611c8d0b7e91b873110e90b660279552856f0cf46f242b3a8b6138a155c72d0e520fba144c8a91f4506d60fa812d04b506462f795a2831f114c647415388ea561a08ec77926390406229962a811b0f941f1890c807b142499f403b850a17b42f58787250d00de18782e91aa900c681585f32035002e0468fcf00623e7434385e90bde18bc33b8621023a002c025803707ee0fc47f98fd7090e00ec19d82951fd6230c45d8153031e00f4246821b039500f600580311f3a00dc0259074807700ec0188f9d023a00dc1fb8288807700f40188f9d023a00dc1fb8ff307e23f4c41d8fd70d0e0f440468fcf050218b431786770202064418092e91e0a3edc20392471c8e10444618973007640cc7f74101859e02347e780311f3a047401b8fd7090e0fdc7f983f11fa620ec005804b07a217a42f78fe70e1e213c3a089a9146500f60188f9d023a00dc1fb862d0c4222740188f9d023a00dc1fb8ff3001617a445d8feb0e163f7c38d84950e5a0ea445a83f11fa620ec13f8fd707a20a04180803b104e3edc7f787c7248e1cfc3ba8bf6806f02347e781b5020200c47ce811d006e0a546eb4037806e04040188f9d001602347e783a91fd622ec7f98fd7112a3f9c1798d7c806f0404005811d011a3f3c0188f9d0d0e19dc01e8feb1fae121c6eb8295031e230c1f982ab112a3f9c179880b1b2e0acc16f8f05006e363a159c08d1f9e3f9c40580311f3a012c14085eb0bd217bc315862100ce00a468680b301e6139478185150e1a20947f7418f811a3f3c0188f9d050217ac2f78d9905e60b641788fe71f6e3c140338ff51a1a3d2c1828bc4807b002c0188f9d0752040408e808d1f9e18b43178fd7090e00f41f98fd3031e0bfc7db842d080e2304726418f9ec600f4080808d1f9e3f5c243862f0c423c1410c81fd1182315201ec08d1f9e3f5c243800b0bd21c2c7ef80311f3a0ea419d81011ec618bc3108ff3007a17cc38d8c5105fa0862080cf6300623e74005811d0bd218bc310847f1fae063c1f98ff3056600f40808fdf0be61c6c15b833b07520bf410c88eb18c50bf6167800b023a0f440188f9d05023fd40c882ff1e963f9c7db8b8b14aa215215bcf6300623e7408e818f07e63fcc23f8fd70566) (ReplayFast.packedGroup 6 0xa5436e900a8e0b32fc4758e93182a3a5c41388e51d321c1473f8c471326285c4508ddf137a285452086490d4a3034720887f291a232c22f87d111e23bfc74a82630b4a1e741178bbb1d12038c09f854d0a4236a2606cc471326285c4be8ddf144224dc32486a5181a23c45dd8e95185e169ca18879d033e22fc4238401052a31746c248279d2e311c74989931436293c50c9115254a285c4be89bd142a29043248b251642305473f86a51a72209c94481d7265e117c0848ddf11e23a542d2879d1dfe09c44728e9911421f2c11788bf1c823a24423888918aa36146318e730cb63d6c44e87d10eaa1d02631c6a5010e1d6c10184f9046e3e949c84c5d87023172606c263074e303262ec08129a131567ae92db1ec20c8c1df949a98a304fc5c34a5594aa2062617c6a30cde311c74a89930b4a1e7450b89bd1e7930a60d49216982b23cc29b84211d2530362378490981311b4aca482f88da20ba602c0a91f71300e362952d0cfe571a5fbd48b279e09625f0c69b28752266056872881a7450407c83ab0b9a07b461187bb18ea0d0c3e7829f015222640c281bb07e2034ca928028974f029c7b0481b8152206a514c39d280926460848a468843108465f47b3948257d2210c4211cfe2f845d387b31d322fdc73247b393221ecc69c8ddf08ea39940f68b251642197c444842f058e113c70b8a490d661f0c43288c30d1e49bc12d86d906be0d4c19f47b39cca1a6c1108a2908ca3a5c2278ddf0d66385c3e187b2974f25cc4c8846d164a2c845d387791a712e9e74a869b132254345dd85b10d9e288449b8a19254a2854520820923f637fc744852b1d2a16c423681ed11120dbc2178e730576191c6c283810eb60214475815b09f23a5c08488a12721264674a8e41132239945d38e9917ef23745244ba78d3621fc2318ba70fa21f6c5fb8e8917764cdc1c185b11ce6191ca7a9065291a227c2198e971c2e377c3598865278d2e9e43f869b1be6234469c8a79174e4f8a4c8ce411d2a2c94590869b11ca3a646018bbb0b621b3c50a935b132234e2601c87f2a9e34e46f98bf78fa21f6c9eb8e8897cf113c70b4be197c2239c5244be191e239925efc20f08012f165928b2113212e9e2d885ab0b322eec739923d1d111ece46e88651d32230c44f8d588f531ea43d94b5d81f6380a4bfcee90ee225fa573d3e3138d2b7e07c87c106811b6639386d89377113c71a4469937611a253ac587003929563aa85fc947f1d6c4bd47cd81f640d2210ccbf188e10847328e7f0f9a28fc524c4531d2d28fe3638a3f1a72292470b8b21164a21940fa888908ea55fc217868f058e3d62524c44f1cc928fe73295e9103926762278d248843311c3e68e7f11d63a5c210899d08de07d4aca83c1111210bc5928b210c923eb451089372c8a4d9c16282c71776361404088f11d2a16c41c08ddf12ce05741c8810901b628e45238709053e4e1251bc5992a852676475882688431f344758c471cfe3a5c41388891a7208840eb8b25164219243638fad20024cbc50c845f021244544ce8271073a377c07c8a390842565421783c1058e4e4c384442181f228e45928b210c5218e40f881f70842067c0e582030086367c9d48d85010e39ca210cb25164228dc16384211b7a0ff251cc7b1064a0d0a51bc1f703e22c94590842706e20de41e083230f1a00a4ac4829f1b0a2acc200499d9dfe377a413c7051d2d15e60d385788f9b39fc41387cd133a3a5c65f84531cc9275e44288da936b03c494b499d988e3a5c65f89731c82264c50c9115133a34e44da8d8508e2285452081db10fe228446587d111e23a543ab8e891bbe4f5c09f9337052a2eec3de8e73107e067c90b49b588e2076c5928b210c9210ec9f782071776021c1319473025a39ccada8256933b1f2c4b9c8e51d3125263c68192920309c477f47cd997e240441387cd1ca611547054901904e2fbc6318455185d209e73f88eb104e240465f43cb88c610e432483ca9203311c72089930d6639946ef87c3103a28545208a35113e36ba199c8a505b6371c1994827997e23ac41389931432445448094251c2d240672588c1889e382a413cbef18a2113c617481d91ba3a623e6c9d71c2d1c1622a8e168d07020495043cb875e12243319044869707b41a543af946a10e44a442e3868e0cf480c8f168557228443f81e308ce26d45398a7512fa267445f94a529090a969c6866713b10a463ed88a10d461e74291959913da299c7b642158c96021c949418f8cb209840f4821482eb2aa459c8453161501ce5c58e0e8057170c0978705253e28fc0ba802b075e2404039818f0522526c3f683af025e170c0c28705274a160c50f853101ea0aac47387cc85230ebc37982850e022e9c148816f067a207446093a50f990a461d782a4831f170c097870502ea00ac1d78073147e063c148816f054b1dbca5e4291850a0cf4573418f8b8604bc382802b075e4a7c51f890104c62e0ca4d818525861fb49d28583143e19e402688e70d062e2c5ae40738502513ca4d8184805705d451f929f05c60a943f685c3025e0e7c48082630e0a2e0c9d29271147206e40398827031e0f2c6b08adf146e300c21c8a1f228a462c85f915d231e00ac389829087970fbc52a83cb21bd24060e4897300920612039c28100e63c62152c12f0b8611d45244073854a)) (q (ReplayFast.packedGroup 6 0x24cc27d4a07940e0fe2713c5b5261124161c78f2290771aec2f181db0c8a21fc56b89451412118c21c899b2a761d0c48284191076251c8ef8a410d42113c7138a349c5f426444e4e21a61e20623bdd1b3142e477c320890d1fb217da074c1b301d100de036877b1c5a544c1348453006e07b49908d5725a649840cf80751d423a146c58e211cf100de23f803708fa38bc6d1cea11a7e362c723837f1b4538be13491e1020100de01b8dc08f9307a432f8d7113aa43549a2812d2a991bee2278e1c806f07a45c182692a261f2432f95c7275e1bec1418701006e1fe4129959d0cfa05f43d34c039d0e2dec73d46e383d2197c4448c031aae5634b3085ef03321b8a3bdcd4b0c8a06ac7168adb08a61f2432b8b391d421dec72388892bf634fc1108465089e518c50e8b8b0202110c4ab8d8b0ea2477c14a83a32ba63e6c06d8847068e0cf444e94f307f61e1c3b292ca8ef7118c43f947115ae1dec4a28b83148251d47474e2d80da11fc47a4d519aa23132608c4752afd2b6e036816788a63a9201bca9f0cbe571cb3093af0de61bec14082850e02059c60887c50ee600da161c2c3061d2b5e322966a8ef721fc23186bb0d42178c56b8adb180219140ed89052cd610e44a28947089e266c5208a0923be54ec20c88cd11a21d0c41d877b2c4d38ae60084431a15389e45396269c431d6c57a4e0b8eb613ea704c6431fe1366e3e08d9a9b8f036c9e54dc5838257126e1c72b0a31188e44684790c4535a623d8d25291600744d54d2588f61f6409f863b04b12f7e23d8378951f11ec1bb406d91c201b23f7c8e71a95159e2278d2086830d0461c45019a4a38f21a0c437181d01b6471806c842b14049fb40c38fee00746e2406d80da23746b6406d9ad20d04061847f00da09d410a8a8e8673067c11b83390425085646e86410d421b3450d8a4f142a47ec32f888508fe1fbc1c185b117be114c0ba8b3d1c8e371c23b8b9d090a355c10a856697bf46ec6b0421586320852036c06d151d2e362278ba8951f23746e0406d818635a41a0806c888f067c11b833927690ace14a830f1a2a22545ef406d888e11ec3d288dd2caa07a432086a10d9a286c5278a21126e197c442831f0b622a3c6e388db0d1e58fc12d806d02120acc0ad884700ea57244864a8f88fe05d2206c40d081628223f7c8dd063d111e46e844708a62e32223c8dd130a0dec23d96550cbe22143f788db088e370a3f7c38306f62374b2a84531bca2a3c3f74dc3916222bc6e147ef8f4a07a432f88850d861fcc3f78dbd1b862e3c2f693f70c7a345404a84e29c07221436187ef06da37146de825b113a1a243b493f68567221446d963f0d0e1b0c1594dc383260e3c6e14dc7910a1f443f987ef102e36f498742b3913a08541594dc3ab12227415f8dbc97130e0c1bf8b889b8311fc227807295c3097454f865f24e64ebc37986fb05060a0440d82d315c136d633e82528683030c35088dd089e36c432086cd142a47ec5c584531bca51b41a08d3f2376391a6d1c4372b490d0623b8485077e22140f6842f058a1b0c33f952d072634341a081c107e23ad21a0c39308ee12141e083bf110a07b421782c50d8619fca96865f1aae086404d816524be37dc1918dc5110a1b64686834095bf1d746da48078eba342a1a0cadf0682368c4034dbf83665222061c8e3018536662278c26863f114c5e04215910a196cabe889c81870854061831e9acf06ac3228d66863f366446e831e9acf264cb388d669b63114c74e4d9988fe09dc46e8d989b5f39140ed8439264a3a6a6ccc93f08a6354674e8d511c8d24fe23d893e9b2f402474d90091cea40242ca8e8a8187238c0614d659d1e39e4af18e848187359406182149b1f04bc9ea40c3818619140d58d691326286488a944b08a623747234d6988a6237474e40c38186085646e8d4a818723746b48d6d1b1e11e446e888503ea10c4a4b9367003a06d4061899314324a9480484531cf23a3c10a8d8a9b23165410a4d8f91ba35d62298e849ad323746b48d6d88a63a826b4c5370356191423c88dd110a07d421886a10be2030c4c985750b4a286c4238a5d149e12842298b3d1ef22e546c5837f08864a8403a92bf0eaa38acabe40c391ba030a6b2c8dd1ac9359e50c9115289634a26b2c31f1a9535460ed966c9a4f113c2298d269227114c6a8431f9ac259c406141198b4a2052061c453063d022e3508fbd094606ac2c6864128ee4eacaf2861b0d423ef40d5924d095a080c221808b1226249406181189ac3114c69f4d4b88a63132692c6a1186a38ec2518fbc9a0f118cb164cf38f7620da669c44f1c6527963e893d0836b07d40da812d193a56d4523494d842a021c4a689e484d709ac65f4ca1917e206464dc847261d222e445842a992316942cf8ed887b7078c9fe846710fe52d44ac83db07c6475a647c2951e423056a5f833e978b07ac10d4973838221ca382c67f0ef109ae478826b178a1c12135ce95182a39fc6478bbb12e61c1469c88eb0b52038c74b8a4d1c82377c236839103da12441358e931112557ca9b842f033e288415d93b5126e490c6c24c8f91d63a5c4b98d390e0a317484b950d1c81320e0548f3898eb16342c78eee81ff003c07f4931a96624c2631c5a3020d1c16479870498bb088469c4c2f888250ca58ec0e3163930366d485dc904f) (ReplayFast.packedGroup 6 0x208e1ae830c903738b462447c988fe09dc444847503ea2e1c21783531069022e036808b2366286488a8c4f15ae3922045c06d1c5a31aa00bc03711d2022c01b881b171a01b484891b3142a197c45a86a10be2005c411888903da1f24227856710762bdc57d8dbb1ac608842328a011ab250e41c9837f0fa61f5c4528e150ef624f40cf82371c2635c410c85a502de05ec854482380da424400b91b3142a47ec320844f0ace25745b18e06802f17c40f4825d025a094c11580168f93029c1cc82bb09fa471c919401784ba07a432f87c9042e005c0e7481b806e219404583d10cbe22d403686a108fe206c5de8bc3151a2a2c5438a89172628cc4118889124e2df413a822108ca28046ac88610fa61f5c4528b26924f07a47394823a36628844e48a1514822a1c54583d1116a39345d6887f146a4a3c46888a7114a2cac5c0481b806e2194045816b07a2197c45a806d0d4211fc4a986412366285450b8a1b23f6477c5278927103622240f6952d0cfe2274570875510260e4c3a2819f037617dc2508823174e08842328d592872545c9fc88a503c21c6a5d3c19f072634141bf8ba701f2343469a8c9d1c952e9e76c93cb0f2634d42d288189047208c6a047458726197c4328889113a54b40f6874490472174444864110ca1a840cf91d90bee036c2508ed9279646e43b18c02903746cc50a91fb0c8221941e888b500da1a842f8847f08fa22f44ae881b04422d8c5008d5928724fe40ff8b05160237243e887d30fae229471f81d3021228cc3bd893d1eb6067c11b8e3d1c76131441190b0903701b48d98a1523f6257445e8a211392290443283d1116a1a8423f881b1a522b34564887f146a4a3c46888a7114a2cac682495d9a8246ec72449279426249a4a9c86502d6197c6f08b29165a39fc1c98a331d6a22240f68ba7113a361c1bf87450cbe2194444889d10ba07b473f8d3b04420e4c5968b290d42067c0dd8dcd1db2036c07c8d0d04723a0464e895312ba39d276ccad11db137365968b290be21f0c8dc8dcd1d02516c3b18f4d1ffd2b461a1834706ba2b4276cc85d08562b749ce4eb588fe34ec7ab8de107263a7c721847d10fe4d6c6f989bf0fa21f6c9478e8b1b0e04c479a853305630ddc1bc8323056139fe5948b2d2b8d39ce23a842b085e0efc729c2c52bf128ce0e08a329c9b118c5d647459ae208640b287449c974f4c6994ae183da029c1cc82bb209656ea509c16b0cbe07a457084a9025a127424f801d1a26117c2c0858710ee16243e885109037204c54f8d0e8e8b10041fe82a1077e206c92f82c70e89249e5a28ae08e8b0c8c3a28374843707ac047821a909f586c3bd471ba366285c8ef86410d42476448685f7017a1c6c08d884f1426249a71ac2370a9138c61c980a72ac2209a045c03711d2022a47ecd33094634d241dc44f1c3d022e01b88b500da1a842f8847f089e022c5b28c4915262a5454c8a97189e309c60b83930c8246cc4328a15143247ec9528d67186a217464d883b04e62ff4603822114021194a8b88fd28720dfc3e887d30fae4fe408488a5188a443c9eb8f5b0ef6186c2f98c4318821694b2e4c9b88ea07d464d8c109acf46cc51089c9142a29046138865152e2a4c45a887f08c628d494788d1114e22946038b2b8fae3cd4593c19f0ef5022e01b88b50be211fc04582730a0259c46b385750ace2df46878847072620ec682837f0886440a41dc2951ec23cd404e863e8a0319140d5844f00da11fc74f8de1164e38645958d3b10763d5c0eb8e4328c651a422189591b0e44549898f60811706ac227806d0d4217c423f8e2d236615d450b8a191436211c8ef9115149e3ef456b8e3101164d9c23a81f51822204c33e868f0456230c3c987c30a0207345d48d631c260e4c1bf85a509462e1486e8e110b7e3852280c8890862217456e8017151a2b8c0e5839306fe110c86d408b88fe15d442391b31432445456b8e310d42285c8ef8fbd094228844e48751142a082411d864503562eb470386550a0235cc1bf844309124c94950845f03a6021c7028e3b0cfa1a3434788c320fe1f0c71f808b1c79140639f92310a0138c67248de7168a2d046d18e1e9c5b113c45a806d08fe378474f8b29165a2c9c70c8b2b10ca20ec7218da388ea07d4608885d19372b749004a33853e10024bcc6b320b519566e481ab087228ca159caf1251d022e3ed808a806f35b403680371c5a114c4bc831f070607ec59e8ea51672195420181ed02a634fc2329613089e04047478e1d19360b3c15d838f052a0acc88190eb21ee0006000844a9937088444486570be2362c64d8e8501c616a44998f6f1cf2042495986852391326e6c588890cae1aac2da93f30a560dbc73c85af010a041ca8e80b301f6157a159c2bb071e0aca32acea5063e0e0c23f8e470df6118c0808c9b1a7e368c23e9613071e3a3c41a86550daa38c473c4c9b96722cf432b86bf03d2098431793af2b52010c9e782530d1208b40149585012a567c73c8d8b11261d6c21b911892f301b418f83830cae11fc6268ea5166e2cec0d5883b1c8e25e469f826f08ca075cb0994b51d1e3ed47424979911206ac23a936703ea10bc6c582ad0886020410089471296477c4bc8f9b19360bea12ac1f504a938ce6cd85610ac612e49b44e318b5e45e2499c5a90c8602143ad84a329a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c3199367095a07046c58e85276a0df42d3896a87372cec59b91b31442272450c92a5142e26f450a8a410766005c3fd86a10be221fc2318a3511a2519433688a7114a362c6f2876f07360a5418a8075015a39e43418e8f2c523de474280e3235d1a0e4bd87df0dc23eba280c65f08a62f0459e8b3924e512b6362867f2a5a22240f4865f0c6611d40e0842b085e4ed41e082c70146547402086c52c524fdc3d486770d0a15921d9c3b311de005a225c4531c8d0ece00b88e71b82352c036801702ce36c48d98a19222a4a9450b91df142a290432083d10d4217c40d585751f7a211c24a84a108a6354459b8889259e39e47bc898522822f042d68083242e4a8490e861d09023d1430b8739114e2294b13433983d21b1432f825d12161b8c115944c81172224ac8405d90fe37ca01bc0f92795005e00b88e9006d005e00b803700da017404590410cbe050c350847f10ca0ce413a8ea31a7a3a6c6f1822108ca35648d992d9113e285c72288910ea22184ae18e82867321940b5865f0d4211fc0f48ea3067239142318e9b16622cd46f191b30766285450b8a21112229043a889c91d0628d4a3280e30ce2362479b8238867321943198a330e29017600b844f1c3601b401b80170116113c75188b50d420ce474d8bbf165e2ccc59a8d3d1bc619048d9822108ca28046ac9427142a229c4528e4523f6545c3a293f900ba067c3bd87df0e350ce619c86410d42284c5df433997b22d6c5ac95c68117005c01b844f1c3611fc432808b166a2cc419c8da31bc50ce674d8c4b2ce234f2045cdaf1895005e01b88e90116005c0a18037116a01b423f844b107642442d8844f1b7612b413a8d210672088470396410eb112b62278dbb15f62bdc8d98a21126e16c432f8383116a1a840f486831c0e11d425685010eb319044868a5d286228f442384a11b8e384a341c44f2366288449b85b10c820e0c350887f08c61cec28888a7114a1f5c3bd8501833e08dc9d944ad843e19bc338825b29f204fc70a4339889e46cc51089370b6219041c186a110fe118c5b1873b0a222b1c56288a7114a1f5c19c877a8897022c32f80170706050c01b88b500da1a842f8847f07a205ac43284ad04ea56a4280844b14661d648d985b11442286c49b8a4f0d061f24444952d0cfe355c969889d033e01d4a7f8755121a2974a68815d1036205c24a8b17046a34d43e987d70ef6119441c8d588f9319041e8806d0d4222f46948b0516022d4c1108a011ab2074c3e987d7114a213a341c6a100da219423f814304ea0f44280844b0eb246cc50a8a410b62190451995a910fe118c3e48b630a2251d431c81eb15962b3c3e886831a6d1d664328a3308fe050c13a95a902d6197c1c185f11a762ca459682212c263a2c3ac8e431112355c969889d033e01d4a7f881b1d0216a449894d0903722449e5868701e647a4014475990ca28cc43f87591be618e40f587d10d072e6c014444b88fe07ec1c18de10c8246cc2d88a15142e28848fd875113922ba457688131a1e0b3c11084652376545c2f2848916a6043c085844b03ba4b72280c47f028609d4432865f0be2379c74f8641236616c450a91fb1a82257411088891aae4b4c44e819f29fe50c451e8dc71d0d12b6045803710ca05ac32f8017070601b4350823b03d214043418a330f9218cc7218641236616c45108937160a2c045818b070766224471e94d1237a01d402c93b5033e2974a1884ad0e9b19bc3388225044653e43a6463383d218ca3e4c86507a20e0c45a86a110fe118c3ac8641236616c439d8511144219c444f88a7114a1f5c49b8891088e19043508a5d2862125458b877a8eb3118c201886502d6197c1c186a116522cb41d988911d02038c2d487591b0e51944df89c1138a29043a88935146a534433880752b9208e23acc865165a2ca41d988911d020a5479a8f33033e17b4441863d171e22742668e750eaa25b2341c06d006e005c045850103d222d423f86831b921c569b388128d070f441c186a110fe118c6f08641236616c439d85111442229c45287d7126e2ba457684470ef514060f4886502d6379c51985011c9218ce444952d0cfe39ca280c86503d205ac32f838308063a7c32091b30b62285c51091df139224dc5a28b410766224474394d1237a01d408493b5033e2974a188c030942087c962825b1b1a117ca3243b390ca1a1c45688ab1e660a8493790992c69022e01b88e9011636641d9808b006e1404b3885668bbb113c68f43b38116366400b86332366285c8ef85b10be2022c0e6814308fe09dc1c180370d4206ac7de90c9219e1284341888908ea07d46089367170e40ec6af948b08621a341d9801d0bba4f3c07d94828d0746cc50c911515ae19562278e068c674244045c017028611fc13b8383006e01b435085f10116195428091b30b62285450b8a1b0ea2477c5278683152e2a4c5fe8c17044211945008d592a2e18cc49e85e50fa61f5c452810f0216077460380bf0eb2206438b871527891a0e320814308fe09dc35085f1035659c4687893d0d06341232ace9f189e59c46a04501916a1404624408b806e0f4400b81430d421f24045881b0caa305c6b38c348cab46cc50c91150c82050c23f82770d4217c40d58ad70caa24f46b9868388861a0a49ec8651e6a0a541c7853311f20124021833d106a) (q (ReplayFast.packedGroup 6 0x1a6c38d87ef182e312c2d8943b142a285c5209399146a310c498c89f1121228e5d6871b16c90cce44c8be7188e2c84592847f07a2219419988a31c81242e0f4888908ea394c2174899a12222d45aa88991d261fcc7214899977a3a4c20cc41903b610e4948819f08c622641c19281075e122473a8671138254ac3a892671d0122664738e9a90431d6405f80171b623704524847f10d62264a7881c52c965864410831f0896118c2298e851b1654dc578946491330f4452488c508fe22642298d4b0666391a44cc86b0ca217a4362888903ea11d481d842f27ee4b3c47a482191324bfa40ec65110d657323cfc0810886081a3bdc3831b651d6600b8821103a23743ac890b08fe4a449bf805109361e7c46e9291033e1dea485c8dd1d3d1e7e3f9879e90431c540b380bf110a36c441081e90f2e3702410c90b08fe2084225490b863e11fc13b869b0ca2114c6a58dc102ea10e40ed945f10d6242c6b480df1cf1242e0cf81c70e362a546b447978ca221ac0e287972c952356a76889c904309dc49f4797ac3253ba19cc58d0f2e51e206fc4bf0c0902fe00b80bf01be055c1328b8311d223bc5248fb3067257ec22544ad90d64b8c19d922a8673114c6b68e8f1d0a39e4092c4632559037e05f80170672049406f84ad25224dfc24d8651089e309c57c81bd121512b69bf849b25361fcc61a929b10fe118c20c87ef182e312c2568c07251e26fc4e38a411e262344a3a8c330fa23114620812d1eb512b694d8a9526fe126c1e5929088334a6c62440df9b820ce406f8d4a824b005c05f833908fe07ec227812525224dfc0288419066612b43cf8e06895b07ec32886010fe637240fd86510c021fcc58188e71c8a4a440df899314422724324869b26fe01440cf85e908fe04b41e58d7308860dfc52b92a10912074c03a808708be38ec70295f90d1e02e460f9027110e220ca6b4419824a42446f088e71d3607ec32886010fe6390c43f84ad16524a449bf805110c604b41e58d87251e0dfc4df83af1482227ca3a88d1204e224474587d11eb650021e5c393037e0a5441386dd201d0496229844f0ca217a4462847f1b622e2c4358333024a391a199c9931432445450a8a411336192443f84630872076c1e5871b2a7628d47a28419040e068419947f3a6fe218c35886510bd21b1444481f52456516c61187250a1649bc7ac92e28597222432882ca824b222491588f5259e20cc410883103ea1b14096847506f2528c9fb402b824a00aa19cc7f31c8223545908b250672311a46acbe703f611fc3f98e4103ea22246118a49164a2194451c85d1936377a3f9c7f317ce2c8459295c7188d1fce231887f0872076c2298e9307961c6c324899328563a5c0cf8a151432385c4cd91151bbe219420c953b040e0ed416d83ff052a3612118c25d2c1d02fe05f81c991d2238c0b340bf8392005c05f87f30461213e324944a8fe73a7c74c875925224dfc028819f10c619442f486c50ef622240fa88e7113a516c285872526f21dca3cfd53518211e5e9d886ce8463059c05fc8dd11c2072438a80bf1b81037e0f4825d24c502fe3288885025a11ec3ec801d017e07d421895750c4610ac3f983c11c0502fea368d4b110a1f6423d886b0ca23b946d889930c92285450b8a19041226f488a8d75109e391421c81db0e36081c0cf81a703422cbc5998ea11d1a41dc30285230b1a19ec250854911b6151c06f82310fa21e5c3cf947725d637f402c84d3114602fa427cd7508a6391c3288993142e26f443584530b4a3b9438d819f1d1e52ec30248398b02007240dc4a121291f2621c84431aed1ea625e860482331e7408c41c982ae07223bdcc4f1c921c6e21c947c89870a0c14283708393005c0e484c328da14dc38d8759a53620ea261d46d02cd072600b81c9116a14dc46e871b16ae4a449bf84c3189e067c74f89930c92286488a8759168220ec39cc1f50e71136e2e484da839307240b34759a896392239cc8891ce507266a5812d08f61ef4a4b801d110a11fc4c2839301f21c5432888670d5e36c43248993143244540e4847b110a1ce434788db0ef6067c3ac94368ef7512c225473988f61ef444286c508fe38140f9877b11b60ddc14483230e711dee35786510bd22354348852f0e7252ac3acc54f1bd11c5600b8a48839330440fa957508621a3ca0c87151bd24d840e490768e73576c0cf926b28962c0a38dc4211de11c562618de910a91b866da86d68957190c2c5929887670ed44e9439b803a52720d8d3150055045650383fa80db23a46e0401780da005c4738dc081a702a42e995b280db005c47783b302d60f4438a80170d4217c403688890cfe239c370822108ca114c0d88a01236635643e88a150cda229c45291fb2a2e4fe408481e103ba261408a80d3274a2f046d28e8e822b04248d98a17137a1f4459d8b370d4217c474281151d1e49c473c8f7927a6167c71a41b191ce36c2036c1b1073601b445e801711ce114c72388e704424b6474e41b18736005c22988e71a7d04568d98a17137a1a842c687df022a1dec0d88237017e12ac8ea4715802e239c56d46e38cbe56ec13a8d708dc30e6c6b046838212160a319c08720bd14062298d528737005c473839a895b118c721439b802e23bc6e08adb076636c428084532366288449b83b303d21b1400b85f10736) (ReplayFast.packedGroup 6 0xc7c19988dd06760c5c2b39041089e4a4443182210ca2222444e875503da1a6c9bf80510d6217a470f84651ab2227c6dd88c311221e4ca0094ed26f227d428592371ac62ea41c989508753142c1d443178ace113c444929110c61ac432894ad24264dfc24d8051062e29c4613928908be10aa19dc16b21210cce0b58be6863f02fc0bf801702d60c7c84888dd25224dfc02883330ace195446e9291107606f434d937f00a2126c2278b6300ba533470d8af90c8e1f443ed85891c223abc70a43338d36067c35885e92a6a0cec110833308ca57a46ac8c31113e30d4af4869b089e533421885a5249630aa199d02f06661c6c706433b8bba113c38d8bf8863f05ac669869b084226744dd85a50d9e28548fd91bb118105ae23f816b10ca0c7c34d877b111223742ae85e90ca24a449bf94f1245618040cf81c7037e0cec1d982210dc61194af48d5918962a5444f8739142a204ca8b95f72872224408487d1188a3c7c50f46e3989e20cc6c643b38d3634145fe84430c924a8452b808703a6142c699433ba522071c328886524561ac419d94f10c024dfc9bc876507661b8c6f395e9182d1b8e43286510c020ecc687455d863e1dec46e88890d3621940b5847f084214dc37187c70cbe07b4a96867f24561d5469c82211d3211946ac8e951b0a227c2d2837f0d9e15744098a151436042451995f72872293c3e88e8910321e4c46186770cf219f431e8da9169613841c987451a1a2b446fb47c78f8e0c7a371c31f08fe1dec21088890d3621945ca8c910d9e285c3a887c70cbe07b4371819f18ba499c5708bba8f8f237469c8e992bd2311a3bdc31f11ba1dec3e388212522067c94d88992bd2312c23282210d36356444f95e92536219423f8813112230d430a8465299a4a3c2d28c0a9133088434d889908c21c6c4aa8c13251e31ba44ccd7b187a20ce221948690434a440cf929b117a22644108bfb1a06264c1bf844324b11f1e23f929b04e620cc948819f0f8e4a246278c4b25124a6c61a929b0d3621949ad8a150e711f1e22f846108ca30f441a86490f8e0e645d848999c8a1c6c5ff48339a524a440cf929b10431c6c5fe477b91ba0c7c34d84210ef620cc4108e94906734b46a48d4d1a1216942318ae7251d1dee18f88dd08421a6c69c8e5525121dec4108e451dea53342c48c7512fe3242410c69b084216943678a1523f646ec720477b98ca318461b84198b4a533218fc8b516aa0c7c46e8e9329e2106469d82211d3e119474d8c491b0e075c240c37f08861b9a20cd291038e1944432922b0d620cec9bf876526f237841d9c53311220a1c9374341a4de3d6218fc8b516aa23747498d3b1cb2088423f929b04e64a440df81c7033e3a7c18f8341102610640eb83b30dce1dec5c48bd888330d0461c8c67207e303a1d9c22103ae2874a3186e712ae2564305837b0ea244548df82010cc601d411c80db0a9e401218fce9f1a764a6c18f8c4910ca0ecc20c8e4287672ebc5cf8439076614ca18fc47f253609cc1cc847d106905fe6e080bf08fe05fc13a80171b6229244358759130a114c6a5831f1a7e192494487c708be12040cf8237106a3c1c851476788c22c523acc65f10d60714b0c964b0426326446a46338fa257da0bfc17f1b81104600e86c12c990bf62e684108487162c9a1417f817e1c5417e88e10ca211fc0b5886b0eb22224a78922b05964b3c13988330ece20c43e481890316042406d8821033e18cc1f3822102fe255c3a88239130a03e4772417f84424cd40bf82428c6711fc1398889259e114c6008d0b1c5618cc6a1482190d61944aed938f0c091f262f491e923e91d6638a886b05fa1d640e296192c964bfc069c0a90eda4ef406947598e2a02fc17e88e11b62358434d886b08a61d646388c3b299a2d8c3238c5920da316c2c6902318bd0d063e483408fe7070c56a47b381f2510217ec2fd1b81030e23b8f752b5e030a218c69b185a35ac61242fd8e2a02fc23f8db1086223d443594f12c321a6c442879703a63584110845305fa09048fd8a152a621b3c32387f304421a6c4aa87b31ad91fce72285a51c9d1ece94785a51b4e2e3c769443188fe10c447a4759abd24a242308e5c886302fc23f82731b6210c42298d4b1d4241346c5844306fe440c1c989848e731b3c61985a5205a3102218cd6108a60bf49448c4c8667075ca1540bf866623a405f43af850e4a320b3c463075d02fe1998017017e29243ac8dc082a707a4b23952d02a502fe05f83330e2a114c477965102ce10c46e04167863e238c0b38d4b1ada391c1c1843910fe039c2318d0709123a3c73c89bf027e1ecc8e64431911207d423a843110d61ce40e38ba08fdf22143ec4759838a18ba199c0bf002e1d64410889906661fbc948937f253606f40e1849b0fe6228c2278af91216381a498d52d1215228e948819f26fe1284431869b089e239c6dd8e1b0b6250ec50a8a1714824e6451a89311c251fce94d8b8c8fdf0ccc44c8bbb0d3610840719537142e1d442d381e914422c7c59189370476239c74a8383237a534403a8059276a067c9b5926700661d32199c89908fe0ccc948937f00a21fbca9a8c112522067c32a844f0e36309a3f7d291033e4dfc25086510c02218c3f988a30fde30d44c98a1714324a9488a88e71c8a16c49cc8e3d2a5638ec7288f2e8fdf))) (q (ReplayFast.packedGroup 6 0x1d6c90e4b818942588218bc67d0c520c5a5bfce391afa53ac73243b99c7235f41dc8e5e96cf21ac328922a8187030c5adc85b26c12d6632892e110a9206e27d881b04052d5e0e286532c3a41ec2508f851cc1279e2f1869f13cd2d560e380df8c9e037a3d4c64f0f5128160f681c1014608622c5c4a30b1644924f7ca050cde27ba5a9c08517d12b5e3218ad693bb276c80e49d383f602044e948bd914233122fcc9db13ba08248ef85f90ae10e3645e838c937726ec66845f98cc217e25a5ce8f1d2e1f6c6b24b3180ca01a48f94b2b8eaa48aa593c6450356080a429c59d10a52c9635f83271e5613fc3c540078986001c0144b238726527438d4b218d52460a58fc01718f12c565d98959802e2daa28dc6590d52071428d8958960739b473089352b32398a4dac9b50ac12bc611081ff047e117ca0f49df8eb6277c6c84aed844234c2574c659275d07f60fe905c82b305649fe438d9cda2e8c1c64ae788ce32b244ccdb7113126aea4589aa95c35394465438d871a34aa56dc5af0106421a12bc47b025a2b6c26180f504ad2b6e096901295b31674ab34183825a060a56bc69d2545054635d887f26ea2a120a5c14b213a0544862414b8296051485b4ad183ae19249974021a372008241cc72d17b11eb66c98dbc8e3f07bc98a444b893a127c41c41038a1e011c3b9871f2a06112a010c0210f5a040a508c0392a7d1c9e39383e88c1328443044ac782de51ea19ac3351a212b1627285e0953b01948ee4a979cae3b2c6344a758ca2196c3e746df8cf61b7a539c67b26f9295e33e93d8949307a412d4a379d8e005c67b4a338b5e3b3a2aac5e90aa90836108820d0c79287e00c80110169150e27785430f9d287698f825a84f3011413c4a1394e210b2507c75d1915281e05980b70cbe567a2edc4e50bb5280627284c6856b0b6c15a45078a0e13ba4fbd4cb027527d64fa87a38b4e3b42396ca9d17a50cde39683370f4527d64fa85a5179927d65e985ab178d1f163e295ad1b85274e5b38bdd010632124e2c6452c1926ee9348cd4934f32dc6638463195926762d08bd091fb23f469c4991894632e24c2cceb094633824bfd043196d25b667c8f9f19cd25ae29187db0b1e257246ac0830c964a9488a88d492bb1aec4f389f714e6565c2b84959864e19343548ba4836f223c0db4955aaae09620f8d4ad295607c4aca40078646001c1bb4953875603e47e5493f88ce4dca18dc5e9063524f60ac87db274237fc30e89fb14ee4dba49ad3811cc5244e0cf81ab286e09aa485c4712bc123569a59216854b1654325887f0549230688a8b4e8523163c14842a58fb6133c152471588ea07a46af8d190e29228e2389467027e52ba382c46f2b5e1b14382489994e23b1243ac1ef04563812121c52b0b7252441214833975211545e0482b876a0ab420a462783d211d44fc86271b8a56bc41d882b106520ee0dd83bf260120ce9ee95f8905711d40f481c10376249c38a93cf2bf218dc10792fc904301d4051899102b5204e0e08f3a8fe750041a347e78bd23c9c64f863c8fc3083c16947c7852a0c3a3bdd07b09dd1d863ed8a368e8f118ca3a4745a1ca269cac3471b9fa20622341c5210d051c560f4847517ed026604c95f88e1b1ff438646fb88ce5052372ca0f143d072607881c8869722241a546e39f4e2e2a32ac0f91055182640187e08c030fc443a45eb910617aa2eec6a11f79159e1358ccc8abb194c3f94501822e3e5a240c43f2c2d114e26186e4889f1974ad8444b8dd61d1a218c6f32b0510ae2cc86088797221c3f343b3910a55f219dc3ab0ec10cce3608fba863f426c8508149209d0c6e8d28fc6862f04b4261949e860f071c56a4243936a0612100c47503d2070c0de95f9058a3d1a0e4c5cd241d05d6360888f25d905ae2918242820307a412e8aff060d02fe84988da80db127424f8a7480b721c479a4017802e23bc02d801702d602fca78806c817f005c05f88e91ad902fe0b580bf10c621ac6e040bf802e01b400b816b08a6594405f805b0402088423f88e9039211940808d4b02ea075c18b84811b150c5e5d087e300a222242f486570d7e2e547b083cb23d202c2100c8e91ac105fe1638426824b34340c240e783a6080a02dc01702d6016c22988e90d52460c37d405b802e01b4073822102d6005c43588e3174223a40cf81251c8a11848dd845312ae25646368ef70ea2445421c944b26e65694a0a82010c96198c16d8239029e016a092c16b002e02fc47488e301ce22f4225886b1742071c0cf87e3044246ec229895712b247ec3a89115137e4a3cb15831709ca41b409293730cc63134742823901c6016a092d1bb12b2445422981e302fe049218bcc4d2b3639e202dd1bb12ae1d44110846126e6198c11c805d12b2445421c95a5282a080402d9033005a0c6a0bfcdb902fe0e8c9bc80ab1f3105fe638959b1db904965ed94b51dcd039e00b88e9017e349c05f8913017e005c0b5847f11c621ac5d081bf038e594407383df04de114c0808d2f15b230046a9846310fe10e40928489137e2904a3a88d11a8e1f4477e412595b20dfc1e58d0a81cf1aa436a8125070605fc2298d2f1802039c6838d471722350a0bfc8e30a01049647184531a5e354c5bf85c10ba2172c6a38d43024a35120b5c01711d21c5200bc17f11ce05fc05f801702d6) (q (ReplayFast.packedGroup 6 0x18944c98a19222a1d3403b8bcd104e39140ed93ef11f6362414a8be71e660fec90b8841171e39da47dc0771bc5209e5e68993142e1d4423881f511125654ad781b7085e0f046f18391104e2cd4739829f152a10041af804904b60d1c10f8d9b24ce3a0a413c4712b5e22240fa81ab17ce09ac14f84111ce51d3603b8a29177d01de47580768e231a6c3a640778d8e01da378c14313a518ee2c796328c53190c7c545eb8896529a26dc1431465135e32d84da88571f6c21542ff84c22ba213cc2ff04f112b645585ea88d30e3c413443182261c421e2d5af15b908060e282008673308c73942258c962532111c86112d107660368df683ab0e0449941b588ea06d20dcc46d1e150556378843081bf1a5c19c40dd8ca212b206bc703078901f61e8815480ef18a431280771bce2f342d88993144224dc50c91150d3601f4724940303b6363414a8be71e66485c4418bda80fb2d145a0839108e207d40db93672b2a22246c683c11ce60e04040829f29a205745fc8e8680ef18a4514862501ae264c50c91150d362f3406f80771c8e500c0ed8d8b052a2f9c799921711062e3c73c4077979a0e444c98a19222a285c3a88a1514821924238823b0d361adc450846903720a545f38f330802220c5c7863b01ba08e410f866b0cde088c112825b29f2074c101921700fa01dc7288b11162623ec43f936f14121f5c26b40dd8b62264c50d8a4f1432445432483d101b63c843c980dd03b6080c03a814f14a9037606e80e11326286488a869b002e2c145808e3b1ca2485c52181d903aa4e5a31dc109027204fc56c93570bbe48d473841b9914235cc43f875726de360c3e8813f29460de40dc85870d1a14ac12d956d0c7607cc75f889c88d316c44c98a21126e286488a8649002e0e049f78081160a2c044b394d102ba02f471e80e11226080caf2861d03aa241c234959281bf0e442d88993144224dc23881f52b5e06dc9b3959511120f0406f8b3d1b1639cc1c08081053e53440ae8bf91d09184e2d88993144224dc50c9115142a2904324869b0d6e0e04040896729a2057405e823704065794309861d0ce6232c3e987db023e24b649c892c81bf11c40fa8889085e0b14aca83c126ce06dcad78bcd0722264c50b875101be2b8c739829f152a2f9c200835f0092096c1a3821f1b36499c6c040df914207d42d889931436293c5108937143244549528a1723be1adc1c0808112ce53440ae8109017a038412d867d043e08b45c8826b0aea177442589e711762e0c2588815139a1f4c3ed852881af37943128629179a037c51489931432445450a8a4108e21a6c00b88a11b92500c0ed887f0eae35549b78ddd072e1f4409f849106ee528c4dc80d7181a244c83692171bb1037e2d889930c9211c40fa95af2b2a22241df842f058a2fbc444936703ea288449b8a19254a1b1400b8d5513720e0404084110aaa2d9c32894d12bf213343aa8307038e13e406f8dea8c5328a45e1862514da18a2558c13f003a4f3a54ac29f0802012419e4a6d945229b45588bc108e20e4434d86491326285454a84c31142286488a92a5142e477c4de8a410d6e2f345d68a8d03b621fc3ab936f17721f44a51837706462ed45db8da90bc21e7433c85210d1a153450e82352bbe2ad41354bb5948214ac6fd93910b0e2ed431b8b5909d209aa558ca2914da2f0423881f5111210bc1629595078206dcad78993142e477c3a88a150d6e228454a825b0cfa087c346822d172209acae985dd13ce2a3406d84a10a762edc6cd8564952b042409f939f177129b62d2859917a62ee46fd8bb68c5328a45c94625989623ac3124127889629b40934625945211c460b839117ee2d945f08a151482313c6268a95153230d4450887f0eae4dbc62287d1027e528c558837906ee0c8c312825b143a18a431c81f3053e161c41f852b00a2010c2f08ded0ee25592312c471072230d45f08a1514821d5c622813f06ee0c94191837915322a5450c92a5142e1d442d88eff0d36005c33e821f0d1a36a42c393911bf63ab4312863709be06e462080292a4e36f414a86471e42227441f87930eaa067c50684f9029e08e25fbc4711dfe0e44514869b03ea4d9cad78889036e10bc1628b650b622f8450d8a4f189a2a646038e7307020a7c5fb8bfb04d621ac0e3840097f7301c4868a5d108e22ec250840129b220645618c410eaa4afa5fcc0db1b360d1a5fbc29f0d36067c11b8401238621a46de8109064a0ddc3e69505067d2fbe238958b092128a62388a2897cf067c0d5840110d609aa5edcb8f1cf52f4e2d885ab17692f36423886b0aea09aa3a7c52b0b725244925822d04561d3c0144bc78c8219245f74a058cba281204cc1e91f2a06ec0e093cf013113a62f181ab0bba282427482028c2b119430a405780ae33125ddc7bb01f2173452b495583d2255496a4791a00e3e841768ff8873f174c1cf87911fed2ec65268e42975f005c6634ba796162c3cae34ba596b61c223c8c5d32c7918564df861523f6290433286630f212e8e5b18e46973f1624a284b919112308c208881c971b04fc5b84b8b9b922e265268d0e89c71d6c04382fa88131e7465d40018002083c68a40018ee21d9416781fb07a24ed46b893e10616147c271820d20623f0c80f8fab08120002061c65b245611dcad787692a52030a5c1c0870b56) (ReplayFast.packedGroup 6 0x4aaa1cbcc15068d0cde32f93b508020ff402280b300360f3c2f688832b3d0cd6362867f12610b4e36485ab0eb640e2097c12f2c5d0156478805484c71154703405588e2015203bd4891d41015602a83970056097c2484063808a3f3202ac4710056179c46c80430cbe098c0a1805504be07a43628a832916096433e86890212018c7a880b300ee073c1d88075066a01f453582d31add0cd65f085b1144224dcaec815a80ef00ac12f81e904b204241ea85e700ea2364021819f02860154362869b24c601dc248826b06f619048d9890d163a285c510884723be24dc79985f702b60a0419b8335094216242d887790ac22d421d8cf3f246e013ca644317aa960602131c02b11b2179c021825f04c611c4a35948b15122ac203bc5ed110601dc5034263aa9e00aa0d8c8872591049e5e18bbf2c622ee203bc65f10b6220cb0f40558e0a00ae01580770362192400b8055024d00ae015805500ee06c40d48017132628645d99115185e28ca0d8c055127101de03b894d00ab239447581b1005601dc02a8bc11326286488a86491c3a06a45a78c2f1c8e4d9c6c5405591e2115403b80551c3d0386040838112cd0156450847104c606c44c98a19222a28545208a170c9200ac03b86c701c2015470d8e070b621d5c0ed887f27de385490b82031196358c09f8e1100ea1f44a51877120524cdcaea956e80ab11c413180e1114206c44c98a19222a2854520802b00ee1b1c0cf81ab04d61944703887f27de232c70d8af915fa358c3e887db072e38546dd813f0f7a0de41bb94a3057a0c8c0148ad51b52178433c805481c322840d88993144224dc50c91150c9201dc11d9367062e386c57d8af71ac616c41c0808112ce0574af280e10e22184a18bd367036201dc0cf81ab04d6358c0fa84110ca211c4444842f058a56bc0408e1b0702259c47d81091c262b545234263805601dc0dac455175106c6260845511d63132015c02b036a06c400b88dd10b906d60d880770056237403941b191ca00aa093c9931432230471c402b8056239c0da402b8056005c42e802b00ee01ca015c077036a06c40158993143244543248b4f2c8a23b4299402b80ee06d40d896451326286488a8a1723be28543248263005600741d888ed0d6e11c4096963728de0c5c70f812703a614cc13585d310fe13a470841b180ee06d4131802b003a0ec42608471025a58dc18b812704d6174c2e681b318824f4c621402b8b8606c431c81ef005506c60978aff0361130603b8c26836b1fcc32484c1002e264c50c9115036a274c5a78e38836b13043638c110d1a1fcc00b89d3036a28ce9b38d7c836b005c5858b0f0352264c50a82090d361104a8a8a430c36021c72f8b99036a398c49a93ab1cc1274e03b894d802e383a499c017114701cc42ec4551cd51fce49c84c191d6130231ac4551d411306260899314324454324826300ee59142998b4f1c3e386c4c98a19222a19245a78a15148221fc70e936f0fa21f6c4518e148a67381c22a8e46898301dc613845518990ee600b8d7c8563005c72f40c3802e398203bc93300ee005c0618865056225345878b0b1c722374736887f09824a449bf8651033e071c93e8d7d11560ee44489401204d0ee614a88650a663ccc4208b8e868313bc3f942b18186239c36281f506820ac21d4d3d31cc10d0644485e925224dfc5b38341038e1c941d442b19266239c43283b91326286488a92a510ba01dc363801726ce3044158868d003a2d345728b49207641fc2ba8b83168d0ee642e893300ee1b1c00b8a9b056307d423a8c11078a4802061c93300ee005c4a686491326285452080c307722c2c7358e390c6a21ac328839511c239b47b3887f291a232c22f87d113a60ac46be49d383b6005c5858b0f1326286488a864924fa10ec9f7819f040e2c5483b8075010e19f472f85d324fd18d600b8e3903b6264c50c91150c922dfc73283a50ede0a540d5931306290ee6061894d1326285c3a8893300ee1b1c00b81f51112308c587839508ea30440db8339111619f410f822d1c02003c14f8b91068e596c73240c3929a264c50c92a50c9224cc03b86c7002e030c7348b0b1cd6274c442847b0fb221d47318599146621ac32883b9071e57441588e5f0fa2133c5ac86351cc10ee62cc80171c72264c50b89bd0d360ee46be906d24fa39840cf879d0a463dac3024a33910a005c5858b0f1326285c8ef86490d362dfc732838f052a15d441f8115108e072c02194e3152a0c3437780be93a7005c71c8b0b1326285452086490d3639b47b3887f291a1d5c9b7845f1cc61f4409f84c110d6274c1c782b093a738e41dc8d7d1eb6500c5d944c1802e38e40ed89931432445450b91df142a192435b8b7f1cca15d442384c0818725344c98a19222a4a9403b86c7002e07d4444936708ea3044217867d045a0b145c88e69161e35f47328575108e2e0c72f80c311e925a632d8b2a929b01dc49cc017187d22ae43288ab115a3ccc0c9829d1c5d130600b81ab0bba13a410184a11d76397a1a0c865172a222461186b126fe10445b380dd09821d941a04933802e01dc6eb488b8782222a47dd1a929aa209a03bc8f100ed0ac614a83fb080206640e38ab105610c5e131847128de0c5ca3948278b4e534205fc2bf06c202fa03bc8e500ed1d3606d82b68c4b211c7c440778d8e)))) (q (q (ReplayFast.packedGroup 6 0x477c0ef83a9073e34fc6268057266a17741968459007226cc491953e875300048d98a1723be1d4450a91fb002e35046278b3f16860884944933503ae06ac2ee95d3264a00e4218953f1212246c20289b708d50e7e00091b3142e477c3a88a1523f60f441cf8c4b16662cbc69e81ab0aea177411093fd266a075c1968849007210c4a9f89090e6e247a1cfc8a101f20e9c8d98a1b149e286488a8a1712fa477c3a88a151482190434d87db0b3258c4a7c936f0212031c24c85250c3a21f443c81e5073e06ac2ba85dd264a080c45d8075102206143aa82f709e217242fe8d7e873f00045498bfd022e27ac4918705065a297401c80ea83cb212c9a741df9bca05ae6f381418002005c4dc882f171503ce32080012366285450b8a1923f6477c88a8c451a6e06ac2ee933523b202f4af28039013303ac53e811a805721a4200400181e6015400b8e6d11ba015400b80f31cda00ac0f48885000239943cb88a28003015407980171cda237402a80f3002e39b44708055002e39ac0798e6d028200ac73485b117c236fc5108e0f126e00044428b0f1616197c0f4847b013235f41c0816b276a215c410416b83d207040dd80b880030504363801700aa39a45f08a19254a285c8ef8e6b1b7e383c6eb85b10c8203cc736888500561a6c3ec8e5f1cd222145878b0b0286197c0f486c51cc6177c23d8955028e35f43138295071e04549dc93f700021f1a0a3c0852525050601580f300aa005c5d9946d1cd904be0d993d281e7015400b8b0b118a050409781df1cca4dfc43192910942067c0798e5f20da4f9473040f380aa005c58588c50282077c7329291033e4dfc250802b038606f40a3812f0d3628ac2d68a1714324e649528e611bae05ac29586470b5a2c2c587813503ca35f41188029064608b407980d88463138463e41e5810a382a0efc147025e00ac0f48055002e46cc50a8a1714821d440ef81e51c1e06cc09f8dfb1cc2499c10f867104b6117c23a88cd10fe38e20f2c1df025e46cc5108937142e1d4450a8a41028e00ac32f8055002e2c2c4628141161e07a44738e69027e37ec2f68e611c7221fc0f2819f24ce087c338938904b5079601581e900aa005c10c8f9500ea10446be41df825e46cc5108937142e1d4450a8a41028e050c02a8017161623140a0802b03d21a6c3638e5f0b5a04fc0ef8e0f036629749e98dd7094239843e186b30f6e4f9c73480db046208e46be821f0ce24d9c12d8e3908be24420efc055002e397c5878b0b0056239c4328e6903be079473081d527a635f40cf8f351bad079602a8017161e00ac58588e71cd2219472f85ad2366288449b81430cbe07a436286c703ca067c52e84a1046235f445588911bad08c60a18017010a0e046eb815d01b620a20f2c6b310ca197c19b83fd07aa22ac420888726c5077e32f81e908ea4d9c444922b036e39cc3b981c103a31b642004147825e015400b8b0b118a0504587802b0d36398c2cd86cf142a285c1048a41137a051c732937f252208042508e391f0a3984a9581d11cbd051e34d812f00aa005c731859b0d9e286c5278a1723be2c2c4628141005619040a38e0f036651646eb884703be38e40b5869b0b361b3c50a8a4100aa005c58588c502821d5c338889f2862224473041df8cbe4d9c47388891afa39a49c0889d070237c20e8c1d102d7239c73441478d3604bc2cd86cf1436293c50a8055002e2c2c4628141005607a447388651cd24e0456c94610212117c12d92011bae1e4c3e188151cc2051c3b5412f80aa005c58588c500562ecc097825d03d22bfc5858b0f14bd04be015865f0e22050402a81e90d36005c5878b151cca383c12e9659036608c471c867d0d121a3c1158101039e531c0b5812f0e9e0ea472f416b90fe08ac346864104ba2c3c731816b1cbe56d47308efb142a12a41cf8a4108be24d4468416ba7a653f47308a1524a2082452081d11cd105063f98711002e01543bc8e6d005607a40a081c50f2e21acb25961909d24ed43d4849b0a120f2c02a802b002e398473195370e3a2d5a0a0c055002e39ac73281411cc6472cb148e5f1cc2038c6d584a31176260a0a0d1b3142a290402a80171cd6228441d8e3910fe232c3e88641291a117c50b87510bc62c3c5848b0d005607a434d86b70fbe1f740a087bd04b6087c11685e50ce6530c2b685270ade375c7308a09072a1eec0f281df08162d741bb8379120e0c9456994231b7a43020a0d1b3142a290402a80171cd6228441d8e3910fe232c3ee87df0b361904a468a1723be00ac0f4810902d6211c0a0945882d704e4084845f00aa005c41d8e391cd62c3c5848b0d0056197c0f486c502d6397c04c92cf0c5a220c7a88f331bae220c1ca82a10c620c9484c416ba366285c4be91df0ea2285410486410bc61a6c00b925b2b9e05ac0f281df081619bc29385e511ee241c6eb8a3b28460e548bb93c5117e129c3bb483b80aa005c587802b03d220ec23a81b71262222c0e093b51bae01140208e011efd050611b819f2b7a05023f9c05512651de602a86c711e91c4600b802b00aa2e9c5d94705834a40da309c6c50cfe17b6502883b03d211d44938ab12bf218dc04b92fc89d30714435964b2c324bfa260c35d067d10461c0882687ab4ed432f8401113a0c2c19b40b98d8a344c55895f904b61a2405c43b19126) (q (ReplayFast.packedGroup 6 0x38f46ea9337066d02ee43b93c903bd00c613586410d3600543668a1723be015c0a18017111207b44728111000a19fc2368391181206dc04e842f077e0b1401483230016067c1f88f9123b1002e002867f03da06dc04e83bf111210bc1628029064602ec44589f90cbe07ec9da8dad0016100419f833d1b7a1e0406483768017222420186d907e61c24915877529fe0ec400583211302269422480311ed105062009051067d04460f688890c821a6c3668a170442288449b8a19254a2854520820923f61adc6f18de70b6237fc450811d1bba279c22f89f90a4235540888075010a4ed46ec819f06de50c46ed41118702050c0ae815b29ba04241b79391255e3762074c0e9000234fa074c8e511e2049c0a080011a82005413586410d361b3450b81270cbe477c02b8a1b149e25f450a8a4103f6000400b88a1022e0e445668ac9159e34a469e887f277616c43ab81e526de117c69b87d10fae1f4c0b5890d108e21245058a2d12c226844c391a31176077c44e875510320e04682844d051a204c79a829501d206ec088913683bf18dc44388831e660a8414a9099064a0b84ab5416b8c821a6c3668a151482000450b897d1a5221fc9b787d30fae22843ab8d3703ca16c45648acd1436293c51089370d6e08cc11b89e70a4205ac45f87fd1002111c0ae91c30c724eda0b5c19f0b62211c2f9884911763cd45138983100e24ec1c080c72385050647881ed1112197c34d826b0c8200543668a1b149e288449b800108da27e469e8d050b620e04223890d108e48ac3aa88bb1031049e1358641002a049c8d9813d182e05040b588e5189d05ae34d9427186905063638001028609c46fc413d9432445450b8751142a47ec11081ab03ae4cd4ad395d2824f049c47280f2824f09ac00a86410d361b3408b8127142a29043638001028609c469f8eff08be4eec6944127802a1b1c000814304e237e408bc0011a1d03ce0008d4081d70424b1840e9827a08c2060ca1b149e2854520936f26221d0202bc2870502045200ac8f1002900b60008d211b7e34fa00ac8e5002a00b402b80c11c3e11544758ea4818309ac3208b6311d614cc01c883280af00540008d2108aa015a016c01504d603ac01691b31432445462780e901e6387a016c8eb044246cc50c9115142e25f48ef8751142a29048fd86410bc61a6c35b81171c3a2bdc57d8e1b184e22840f281ab0aea075c99a85dd2ba619cc42488bb040600b429d80c12a7e1f6c292891f119621f45134117a366286488a845503663134079c08d17ad03ae00091b3142e477c5fe8d2114ca015e4758d3e8073099c0f6958d1aae0664604401584d6190400080150cbe00e45468a8916fa2f0c5b18bad03da2224475846d18122f04445842f036e0efc1628b930722015c04e8029026e0c8c0ec84530fe221a436c8155113a56b419f409d83820a7c9da8401008202666de83250679015e34d8bbf00022df48d98a1712fa2f0c45081e50442285435b85e30ce6477c5208a87151619045dc8127073e1f6c2938525022e232c43e8879144e1c1448f91d9142217da01cc8eb04ce56a44b9800100723504110950d1c92570496c40398cbe099c10d8641007208848d98b63142a29048fd8267105e391cae0811c8073000434d8d3d159634fc5678029007228545208d0f074e124422f93bb105e34a201cc6cb0d9216646998db71a6d0056475826b0c8200040ef80f32366285450b8a1923f6477c88a80151a7e313402b81d7266a17748ec82030212036c1ce8075030a16e42df8f78802b09ac00080f32366286488a8a1723be1d4450a91fb03be19042f1869b0d6e05ac1d380151a82313c11081d7266a06ac2ba85dd2ba6080c08488b701b601d433981850a7616e4743401584d6077c00a80f302d60e9c8d98a19222a285c8ef8a1523f615a432085e30d361adc450814103562f342ee809d04424cd48ec86732bca02f401c853b0131027600091b3142e477c00a81410bba12840d58a19222a1b043208acf013a14dc47e865b09b236dc39f85bf2bce027c28a8d0500ea024c01487630ed249f410185ef1a52074c1f4409d800234f48d98a1723be00540a085dd094215d40d58a19222a4a942b48d350b7203e42b08793018208d49018d330b562e0c84f8d05052a18fc04e932a818315d442591b3142e477c2ee81ab1142286c5278a19222a1d4450a8a410c82178c34d86b70ce6574c01c80c101d6247c48d92190a5246dc25887d326de204430e84f1040505064508001236628649528a15148219042f1869b0d6e312c5fe8a99044229a46ac81310ce630d422f8c550a42301c5cc9391188216ac3ad84f509f23d0403a87b281e709ac0ef8641000200748d98a171436477c52780f3028214dc2c683a91a7e313475080571d4a08845d18bcd0bba1f6c51e8b4b0a8a25a440843a9800219042f1839f1a82313c1108575116e530a1cfc6410bc6000411788a11a7a0884a6140f3800246cc50b91df0c821adc0798c451d2234dc7478e8d0356177411088a10b4a28f429d89e683bf0004363827116ca2df494496631725050600a826b0c8200040ef8c431d063a1c7428d35236606ac2ba85990fb658c40a0928914d210ac0eb8a191a36042422f8e3d222a22ec62a820310220bdc6c041df87a209ac00080172366285450b91fb0ea2) (ReplayFast.packedGroup 6 0xdbc2178e110576191c02b8d62824f1b1c14740d5801200040d28d3e81a307b44448555099a2d62004c8f1002a586400480f30286000434d86c704e2313469f8ea10c92264c94481d71432117c99792a50212044c747852b239e3c7473c80bb1b15002600a961911ca1b1c00080f3028609c400a886b2bb641b442a819f09420554110800901624a2422f8eff0ab102c66278a4d1869002600080f3002a21ac83695db033e215425083af0ca20c1cb2788670d8e050c1388b67111211b42488303084e10bc1f883c103a607dc538800911661bd43b983a1024d0026297801520da050c058848b0002067c2508155075e1abc2f491a50d220354068812707420d1492485530b063b5caaf8fe1028a0022093cc171bb2049c6f1415597fa34f46998127a35616c446a8a1881e7239447880150d5e049c07991831d4a044622a8e1e81e7049c088801501e63a945e18c4f01f20e9c32481d7132611549978a191c3e042488a886b20da21544898e7b040601d404381851b1a154c80641278222005443386af02aa049c8c181b517822ce44e88e790c8e2e8c23681b2836b0054357918304421a6c4508d5908be06d41d3950a8367099c328888903da54cc045926503320c64b0495fc824f055408880150d5e593c0938bc1189a2ce41d386492512075c5d1845f265e2224084814f1c3a07c4a8a88590372362a0a7c8670ca221acaed830716ce315483681bf24920762093c155022206cc09b81b5002a593c35780f9074e08c409394a1096e41b426b85c92426053a118c221212e1a6c3648a1712fa098c34d82211142356422f8015111207c44238859117e1e4c1a381b905bd07c632881f0824f049c70841b38d36055411088a11ab2117c84b80152c9e0444433865100021b1c43595db060e41b41d781bf12020e9c11881b31c8908c600a95db037e067c43583af20da1944183869b02aa08844508d5908be425c08888670a6e03e41d382310c8e1b242d591d9142a2864952823316b228e484c42339482191c45082210d361adc30d860f0c32133c268932f0ce6232c05e811b0efa24b2118ce3b036752740ec8b6718aa49220aac111002a1abc0008b7d1a7e05548c181a588aa34820aac0011a7a00545fe86491326285450c8a41254a069422a8d2110d641b469985ab0ca221ac183800502a906964508d3d1a521d5c43f8ae11a6d05565678acb11122d6426684cf0aaa34dc7ea8a70829f216471941118222379422a8dba826f18d470d412788aa39e208bc1ed1811044600a86512c3221acaed83072c9e41b442a83af037e128408b82211bc6305c5c98dd90ab219244c9949d073a16ac5b3846d14321d5495284fb09ea01d404384cf0486367c6c140778d36501a018c34706860a84157401591d60052016d0390d990056478802d022200c413581b3002a24341f6808d0c820884a18869b0d9a28644bb8a15041247ec6df80771d0a23947528ba31bfe11b444481ed1d1e10bc1b782ad057639e46c58381010a0be2088c26b0c82005434d86cd027a00c46df8c4c805b09ac01883d1005903a642388bb2516227205dc5b1070202143ad82d32a0213e202bc0852a3500c6018826b0c821a6c3668a1523f6015c05d8e0727fa239470f40bb80ae00c400a869b08da02ec144888d24a626b43fb8e14817700c4093805708da07b413586410d3600543668a19254a285410491fb1c3e197c4448c09085e064447882bb1c36358c2d88dff1c2a1b04959863d242a384202bc031005a09aa018c8f1006203a4135864100ae2e8c4728ea480af00c40748057118a02ea02bc46d024e07b444581b700623a8459e80e904421a6c1358641002a1b3450b91df00ae285410491fb0286005c7528dff1d1e37941c888891812027421783bf00160b140cf802928620c8c09b8e8502aa114a05dc8e508da049c0f681b71bca0e4434d826b0c8200543668a1723be015c0a1801716be2224604809d085e0efc00582c5033e0fc401491d906461d32018c8f101d20884093803101760e4447285588177239409380e90062197c13586410d3600543668a170ea208842f291df00ae286c5278a1523f6156405d8b451d4639242d881e325b24cbc9d0845f0212043c0858e910222067c48691d9108e22eca678819102a1d543e881df113904465a28b3f16861a6c32086cd142e477c02b8a21126e005c0888847112a24340d288ff11ee26044b089a11ba208c40a781eb03ce20fc14f8006846307ec1678295061e0a2c22682bf226e05ae1928dbc829f16c4000875d0702111a088cb45000a00042008f35053e1d741c0811103d6079c003411182864ed419b8075239e209c74340bb8cbe005413586410d361b3450b8751044217948ef80571436293c50c92a512fa2854520820923f6509c450811d1c8a2c04583845f0b6237fc0f28e3f0222067c48691d90bee50c44238849117602ec44e875510322044a67814f0fae1f4c936940882231a6c32094270d9a28548fd82091bfe38fc1108a170d6e22844f385210b622c1c32f91df00ae286c527897d148200040888847112a24349e288bf094214e471e921f1c7605ac6ea87f50fe236f20b5ca21126e28649528a1514824ed422380751016200424984f88223047422f8b07000a197c0a18f350eba0e0405d889d0eaa206440b879d0fa2))) (q (ReplayFast.packedGroup 6 0x32345ee8c730f9631fa058d12721f60b7488440a18c92075c95c949880f719240eb94b7293101de1f8877b0c09015e47280098012000434d80571a7e3a9474280771c8e23c420c8ea080ef23c403b88890002015c69f822100123a1400a86510d363a842d286cf142e28843a8893708da01ec62681ed01a210bc13382bb1782362c9338381033e4e9c413407b80ae000469f869b00123a142d286cf142a11b450c911523f601dc70e88890442005432481d703524cd4a8a9431040604246c58bc100ea37947b98f5d03724b6c16082970646216442180d680ef015c00080150d8e53c4236807704e23bfc6f24077802a015c47894f1189a264c50d8a4f1432445495280011a7e075c0048e851d4216947f081091d4a28545b3875508da21ac59c8b3d0ca2005c1ce807701ba39e433d815516b6362c7ae894925f101de1048b670eaa21ac1e8888916722cf459d8b3716aa226474784590c761f6c4d788a7114a2044975879b09a6289a02bc07b00ee000402b81a480ef01ec0048015000201dc3ac964b11e2099c25080b10182293469a8d3d01422df2060ce871d4602845e140b19c7a39145d680a18b4a1e745f080e3282d01de478801510d60ebc03d86510012000434d80a11a6a35045678d2917fa34f4450887f171219244c985a50f3a08bca288a170182031c69b845f137a1f4493e8077072234145be82950262100436e90108143000400a886b00f6194400486c7044202c432481d72002264c997845f142e04240508e871d4639242d2879d0ab23bfc13880c724fa47646c680db052a40347808f32818f26f40cf8605094247fa050ca1508be000400a886b075e194400485e90d8e22845268e3d160e3914060863b171603f43e88e3f1dfe0e441bb81df06f209c4192889d2b5a1d2c4f9900d052a064c15e8d0d07860fea03dc8f100f602840048145022207b41108889002a1944004869b1142356422f842f018e03cc06a89f51e1e285c50d897d149e04dc22a8e1a826f2284444869b0f3a22fc22a88471752227415d87551ac60e0448b40f383da088400a85e906124acc079858d045e148c7878bbf26062852079c4551c2901ee47880a1022200240a280a1018e222400a865100021a6c36388a108da04dc2d2879d045e3c3c50a8a1723f625f445f8455108e309c6dd8e15113a07c499a8df907221b0433c810904e22e5c0a1807a818f115470940a18012051400a865110d623c4a788b67075e11b43aa80a11d0e2d147518c4f0b4a1e74324899303ae286450d932f1bce4a9488a8a4f021220643a0837b0fa24be41bb83791b1a0c8c19282c7058a055442f926b1cf60f043d48708814300545b3875511e200240a294f108da21ac328869b0d8e06cc07e81b501ba19e40508de3182e37643ce822f0c92264c0eb8a0d1bba0304997837b0fa2042403d81431b5102860da8009028a0054a78846d00021b1c4808009002a037433c81b311422d9c3aa88f129e221ac328869b074e031c6258739188216943ce822f0182285450c8647141a31143e88a41254a04c42c392f92722160c3a48c0709f202843b982f105ce0a848a440c7828603f45b3875510d60ebca7886510c92264c0eb8a19265e4a9488a810900f62cd473b8c550b3e03cc6c4407b9326286c5278a19222a4a9450b89bd0c92075c99788a104421a6c6ac87551112194400b85a50f3a08bc06088190fa2232411880f310360e1403d8989124a046c06380bd0a9908c632481d7265e04244c98a151482286435b8e7125f20de49c885831afe1f24163861f01423c6c1789024836b00240a2801511e20884a78846d036621ac1d78b6711121dc43b48b55036a378c60b8aef054e08bc3248be71bba50c444c8b92836b0054004814529e211b40d980010d8e240400a886b16aa23c41d794f111120e9c0da8a99189622641178c44836b21ac5aa8b670ec622841d788890c92264c0eb8a15265e04241188b3511323274746858d2b321f440da423190d62d545b38763075e194406087d100da32740dac37703b20c8c19283bf10bd06ce450801516ce1d54478886b075e53c444486510be2000434d86c71d062c6c58c8b17188619244c981d7142a286450d932f14824a9488a8a4f0212376c6fc839104e231546c081551cde1d8c3b48b55113239f42cc87db29f24dbc40880e90a4a21f443c87930f3209f450589cd095e06cc191832514e2222c38441b3867e459c283916882ab19242d580f2828b000469a8d41028a00040d2414580022b3c56580150ca21b1c43588f129e22d9c69e8bfd0eaa16941178649132634dc50c80c11a1e4a9488a87d108da37e4138813118aa3d6c6828d33010e49b4079c0871035035613380d183da19449f49265111217a423681b7022e26a418c8f31113a1bbca768773089e19d491d400991ca002202bc4551c3e2934703400991e2035407980150d36015c7508ea50b6253343678e47142a28648fd8209254a44546ff8e8f08da1b0400494a120da4cdc8e7831906da109a004c46d1112002470e80d501e6050c00a8e790c8e049c626855d03da045c068842f0aaa0c6415d82c501664ef2093c1d71851015e22a80d504420024079814300021a6c70f8e1b114229346ac893d0b622f84703845f1c2a36ec50a8a1914422224295839114824a9449b812703da) (q (ReplayFast.packedGroup 6 0x21f4008936e836b10041fe82a1259506c65ae834303b20c8c1b0938282d7128495f4141835a068c47f4117908a18949e940e18ee2478c1c480ad1e86524a06bc79d06aa04ea005c8f30016098c0058cc4813b015c6624099852a18fc54a80431045002e479800a812b02545e2400b80160e8404e8889057611b49b38098813b027400583a101ae0a5408b88e511e205040b585fd1b9601d4070884710d609ac02b86a71c8631245f381db25f50386005829508020fec93b935701c223e20b5c3a100ae23c40a082950eaa1dc444a8401033e2ef47218e9b1d3e312473a88a110fe076c2d780830c960a9490b8e8b128a252c09f8a4113c24dbc27c87d1099a161460d85e0822f239408b809c81af035c04e411780ae044206bc05701ad0276478800b013a4d9c660809d001611c408b8f1d04be239414a83a10d322dac1608a17143225f4952911503622a845528e45196a16c4450816b17c60a541d0840107f63ccc0cf8841171e32bc041921724da1d546e593570bf906c65b582c11432445450a8a4103622f920b5c847112a22fc1878793057e05ac19f41b183b60a546638cc3155a2aa4450887f0eae4dbc65e87d1027e0de402a83770f7a0afc192883f1b7a067c0218051242e4b1465c41179982239400583a1013a05046568b6b17ca076c32482c11432445450b91df142a29042388cc719862ab45548ca3022e228443f8757086a4d1c135936f197a3f1403a87d1027e32e402a94a30ee212fc6fd956e828311c412f823281c3002c14a83a11e6641b47808c8e81ab10040cc83fa813b002c1d08243057611b44448099885e07b4147405580aa18e42708a4680ab474c2c3868d1439002e47980550016015c6c3405580163202008c73d0c3d002e4798011001601544788099051a038204cc00b0022015459680110016035407081b504be015423788f12b5e0e440fa81b701e6222c6248081111210bc16295951ce60a7c5f38099013a419c82c82ed063201248408a9500620c946cd95ac81330a7c95b809924ed03f66cd8b5c81c301545de40d58022002c02a81b51c860154079825f189210ec5de808111e20e4402a828d08e2015412f86c51ff245bc04e80b72af22ca4596865b01c2455c06a8413045609248b583b1079e216c420889c81c302dc3628bc9059209e405d8ac303de20fa06ac65b22de3fe43629157082645ac06a824f05460ec402282e881ab1ef450e83cf10b649da05dc65b0361002e00881b504e2015c05d88f1001603ca05dc01100ae3a7400880570176239474f40bb976234ea008c8f300210276247907c802323c407e846d036a027413881f5036e56bc1c88889085e0ab4162801115762ddc5f98cf919fa02041c085b12356038450c8a21143604244bb9115126e293c12d8a4702ba19f411680db017632a444582af053e2e443c98d9b056e339448b94d9064a1d5466f8dbd289102ee0408441185e0fac17c401181fa11b40da809d04e207d4444842f04fa56bc1c882a700222adc5b98cf71ce60e0405d813f06be33bc3e684e719cd02ee0fa88892b5e2adc7398cf716e6222c21781b704b61a341578d9b19ce139c6778da90fe20d846de8a94802303f40da809d04e207d460482a7077e09f445e846d111210bcad783910d3200441608a17143225f495280bb06be2ac454a829f0632050205dc69903ea222c444842f058a06dcad7825b0cfa1a341168b91178e02ec73982af0f26366c45f80d5108e2a5493b8361064a30343e281070de22d4a05dc01d2c862ae405d865b155d0abe44481f5055e39ca008c88903ea11b4ad78a7f16c22dd473986491f5a2854008825b02121d845c640118c923eb450c9115254a285c4be801114fe1a64236888b111210bc16281b72b5e0e4433e8689172209ac15787931b3622fc5b78b83045e2db4adb8b70855f0a7c1a3833f16ba032c19287ad08010a9e66080fd013a06d413881f5181211b45b582a702120aba160cf0f1f5a16c43248bf0855f2f940708cc2854f07d412d87bd0cfa48340f8826b051746cc50b91df022f2f945328ca2813b23c407e81ed036a097c13e865f1112045c5b5800b19820a2c662400b88da07b4444842f058a045c32f81b72b5e0e4423f83d1000a53c41df867f04d6027400580290c020c64191833d067e48acac080c90e42288a145c191198631e42d88f0f142a28648fd8209254a37fc65e86c1256618f465c84cd0c8e54ba13ec8e5198d03f64798cc101fa23c40da825f048731e44728b6b1982331c45e82430cca1a6449f8cb2848732b4a918cc2836b37e447981b50722090c24841b5836a0a2c13e8e42851723c414581b5189210ec1c89103177a0a361c08e9a851706d413ec05701f9090e23881b2836b23cc6fc8243036a098e02b8e9c848706d41c88057092211c42398e4300ae34ec5268e9e836b06d4662423391b2179ca35948b008604fc5bc8ab0836b0e444728491036a3302118c3b12b7d077e55983fa836b11c40da8759037309ac6568cc714d231e20dac07d194506ce56f8057141d00566a7801518f506960d78a42828b021c4b841378c92020495c91aa822334ec5d88e9e81fb2f945b58cc5195a19249f791a11f5903ce74e80d788aa386206ac5a70b6233a2060c0c1191103466808c7b17e61f2c65940c783c6119ca1f92208183) (ReplayFast.packedGroup 6 0x286488a92a5142e25f450a8a410d321adc2f181e510922e0c0088cb90dd2196c3e980e88073331c011c7cb1959007666388bd18f219247d695090812330a00ac00b000a09b401c8e9d00160014133826d002a008c01c88e5074e03e42a78a39022211b4031806d04663d8424e849f003a05ec972406d8016099c1368111189209ac0d58e9f114209ac2368889001603e41d38a390a9e09b41338b2d00da0a7c04e809907e605fc6de409d91f25384538899681330a7c236800b01f20e9c51c854f07fa06d41df82c7051e06c4198837080db2cb46c3864501f2153c1a387930f8215ac42383fb08020f0447c80fd24ee014416384d705d239d4924808706f24f5cb05816d1b2e44ca01cc0570047002c002826d1982005400583a701f2153c00288e514720274005826704da03e41d38023052a241436e8323007206e47b0846d02f6059422582328073593cb11402380160e9c011846d0072018e32895db2c9e0c1c0a781bf293900e60118be504d619247d68a19222a4a9450b91df142a29040058cc7117a320466180391972021c6c885ab0eb632f427c852b02624e4201ccaad08da002c901803901d632f201cc649001603e41d385c90486061403a80e7108e36f49e284a109ad008e5f286491f5a286488a80c118ee06e4aed886b20da067c6e98cb8802b002c002826d11ca038466088e50016001413680e1074e03e42a78267147200e4b2786af10ce426400a802317c900e60af826a80470b046638ae718f1005623681d910b207c2002c00b074e12444798063004600e44178015052a1b7403680f901de55a400281bf10d60ebc79987031a19001614a80050d6a026480b889510d217bc1879225098101b614a854f120a0c8c1ae836306ca0c3c036889524d6026200ac00b074e124441780390046018c22f88e511e606cc0ef801501a2002416e40d190d60ebc66080d10d32331c65682f1117a58e41708a91025636dc935401584d60b7c00a8cc083bf002c41783a711e606cc01c80050046018c07c8a390a9e077c2f48651037e071c435964f10ce0a3c84c8181113a07e411841df80160e9c248882f0046117c47288f304d6077c004801582222a5c00a41df801620bc01188e511e633040688bc7059103ce43588548073008c00583a70922117c47288f3105e038466082c117c9009e00980270332284a011c06311ca23cc01181c5037a070c0708aa90016197c10d828f00722ab468640e1801203ca01cc00b074e12441d682af0301008e00583a711ca23cc01c800901e656a44178023050e0a0c14082850e0e077c71881b28047002c4728039001223cc07989732b520014031828f01c2008c00e844b2ad216e435a87b881c3002cad48973051e20bc002865f04360e9c6868029075a060419181f9067a0d0c15083f701c23c44a828ebc81c30c8c51c852f2132036444e8689046100e64798cc1001600e44b995a9000a197c10d8063074e124422f88e511e620bc070828705060a04142870703be38c450740e184d6002c1d3828b051e038407c80ef1a1a1ad4ab487b8851f04c41cd40e180160e9c1d68181036601d4070428b990602a400e8fec81c30a3c15f403984d6018c0cf800b074e124422f88f3007227540708cc111ca002c1d3828b117a0ada070c65f0436320c0548fb924c2038400e81e71a1a0c5a15bc695056d0a2e68086410d2a32ac67f884d23be285c09d86c919d63014670406380160e9c24888e511e60a2c3288063001203cc00295db10d618141fe840109de0be416e42f185e203446569639198d0be62f4888916ce107c28542f197ea2fc45f98beb045e2fb2031c06300160e9c24888e511e6330422f8be508da0b0632482c11989018e145875900c50b865f88be30fd22fa216fc057178e0274160c2c1198d0a2e00588e511e60a2c41782dd19810a2e14588e500ae2f1c04e82c9998e002c1d3849108be20bc160d48d19590a2e1458d9304d6002c1d3849108be239447995a92ab625cc9e08d711aae084c0d9863900ea0b0415f82c905bb044474e42c999f633dc67c8ab71962339c4b68cdb24be2c8c43f85a10eb6175c38c87d117350afe00580570d2a190416488bd057e39146748cdd10fe3672164c6410d2a33fc67089850eb61b242d5938a8583084c03a800b074e23942488d5711e60a2c9e081b312e6556cad48d9304d6117c1478e9d1b26178c74f8e750c86390c5968d3b1cea4fd459184cf0b723a2a147c00b00ae1a54320828f117a0afc7228ab910fe2e7c59142bf857e186443f8caf0eb61b242d58350857f5144a7a8589155e2c8a15bccad19861fa465c428f957a33fc6708b230eb61b242d585b914322eac678428b84d623cc031828f00ae057e145809c80c7002c1d388f30922197c9e08d5710e6084c10b821b036602a40f382af01de05cc0af8063192e112c38d82e90de64924ace42af8a9e534c191836306ca01b492f42a7913656fa151cb5511310a3e0798cc0849f093c4fa8bcb133a2f62146c765062509f63b294c4801723ac00542798d0e1a04a2d926e84e332ac0008e3684c7194c91b94b91df248ea12fc663127d093e3d1824e81cf196cad78889113a1d8c38481b51116067c073424f89b63b6c2d18ee2848721a415084b90f821da439a4233ab5e0aec96d83c12b110766ad783048023))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc39982810aa6064c91b902701ba06cc44e419380360a5454f94aa80470a043e780191fba23d4431943714ea1abc2f487330d8a0c5c01482a9045606642568023032501de00b80011ccd008e37a852d0581006614086c50b9a04b41d383a3077a0fcc1f280f908261ccc0c281c9003201dc04880ab06160bc42f785430f9e008c357878906020a1a0e4c12d0b9a0e9c07c818507ca09741de873308260a0436281c9143e1f3c05a82f10d5e01a417e852d050f0c1c2aa41c9874603e41d381b1064604b42e683a701f20ef425b833b074606c420983f305020d941a240198b9a0a0400c801f01e2072414381850d5e1042209c04b008a0612208c0ab0f9d036619180d88817075c97d44098db221a41fd40dd9106221c15f829d1185015609f8054801303740044407880e0022011c02300110dbe1b7800885fb0bf40044397872e00221a0c34100111016806800887e72eec004425784ae0022003c00700110f964a98008867f0cfc004405b80b600221eac90500110cde19b8008806f00dc0044309861200221e5c65500110f1679a800887873454004433b86760022182c30500110c0e1818008877b450400443b9a796002216fc2df00110ecea69800887633d8400443af9bea0022164c2c900110a7614e8008875b1ec400443ab8f5e002214bc29700110a7e14f800881f703ec004433186620022195c32b00110c96192800886470c8c0044295852a00221d4c7ab00110e9e1d58008874b0e940044395872a00221d1c7bb00110d1e1a3800887431efc0044299853200221cfc7b500110a861508008867b0cf4004439d87460022077c0ef001103d607a80088737224400443918f860022171c2e300110b6e1c880051cd101860eb88a10c8a10e49ad86fb02ce01844a282da81f303e400440318062002216dc2db040d085e0028a36812b07a46e28217012a06ec55883939eaa00a21c8c0171985064e0c9838f860e227213cc889058e10ba0d9c1b304f100c60d9803086e306cc7544055836601521b7c1b32b0104d60d9813486c706cc7e0435d836639ca05fc1b3017d095e0d9825686ab06cc4d540078366001a010c1b300410d460d987ac868b06cc50e434383661c5219fc1b30e3504060d98100840306cc1004339836657e219bc1b31b350c860d98338862f06cc40e4309836611a2183c1b321310c160d983c4860706cc70042f98366526a178c1b3263d0b860d983b285bf06ccac442dd8366551a164c1b31a190b1e0d98a70832706cc0c942c183664dc215fc1b324dd0ade0d98dbc856b06cc3f242af836649aa151c1b3148d0a760d991b8851706cc3844029836600a2143c1b3136909ee8bb83ed227109b62728772829f053c1f283e12299099e7538eab1d7216547634243857210b2119c65f1139002e663800b18f1086e119821b048616442cd8ee2848720e4119cbd5046616642ce8bd084672f545e785b11dbd086e776872d0b4e3b8205dc1b301761f92102c21b040908868d991a11389086e00b8aa8840b001458541f9871e00220f8c33f00110796017903c83bf19eca4a41d986323cc442188c28257078c23086410255074632481d708c210e4a1e8206823327dc08c41b9872600220dac4eb211d06ce0028b0f002e2ab2002c005001106c61a18008835b0d1400441a3890e04920bfc86903a10506b0191b280b309ec13f8414805f01640d1802f0bc6076c0a08907125225d402c899b023605fc504841b09a60ad20bfc99912ea21ec44083bd056a10520bac1db2859023632086950d9a28844e483830119057e14e802a8223190434a86cd1442272450c9115142a29044cd846310fe512c46881af02210236046848881af190434a80d682ab1fd47134061914219142f184390df60544102909715e601843a181a3035a08a47af845c829f450c1f691848013053c6f08c93002e375c47288eb0011053e649801711e6375a095ca51251d049642388bb1c410446324948d03b610e4a9d8489040e116c4b7903281fb1a646e740eb84ee0962074c4ff0a1a18f2073ceb3002e339a070c01719c50376358886c81a303c4297855681830ee4640409d8dea05d429a409980ea01ea03bc17b02ca112ca4d4063851e0dda02bd10305ea417a011c5cd19e5001647888eb0009002e0118be4800b002c4858004803b330c2d28cba802b477c3a895d323f21772008c221273651a2002c01d001600141368e9d003a0054005800504da004413388e501c234ec77282211892075c74f81111d363a04596846d2b5e2224450800b0f3a015c135886b16ce1d54031806d1d1604c415180dd1cea19e42d0807718aa021c6c340778c96080c4a2894b148227844a1406d8b1e18ec3ed8a4b1021018e5b3886b0ca211b4ad7800b074e067c5f383fd0c0a0a7c03b83bf0a0e53b464e828f0249015e3ce8b2d1142178c32281ab12d615ac7458847026231546c380391cea196c5cc8f5b24561a2c29887f50ed22e9201cc5a10eb6581200ec0570023002c002826d19820054005800504ce23946628c790d322f9400e8ca30c923eb450d8a4f143244549528a1712fa002c23f81d70072222423695af198e22f45568cc319761694117879d197a22fc22b8131108e26c462a8c81002209ac3288b6701d21d543e881551eb632e2008caab154e19247d68a1b149e) (q (ReplayFast.packedGroup 6 0x46cc50c92a5142e26f450a8a4123f61a5432085f100aa2dac2018aa715560b3c0178cc7134e21fc92b88cd05de234463c866d114e229465e87d10fae04b46c78f5b1976007465c827127a612942a4854713d200d43fe8915022218a427d84d1011100be5b5802f18f2001465b91b31432445432084030d8e2a7c5f2944b02ea067c18b847b10ea0a5441f402f800a32dc8d98a19222a285c8ef8a15133647ec34a864116d61adc5538aab08c24b6481e822901fa0dec09b816b17ca0884942802f03a105ae05388dd0dc60a541e1882b022904de0028487196d03f60028cb7236628844e48a1723be1a54244843308720c5c5f280a7073a0a541c4831519721d5408b8a0d19761e4c04ac0f9068d01562018cc3000a32dc3638143070616c402a827518f21d9c12f8433087210dc663831717ca3204ad4865f110a23743ac8cc5197e3c3c50d8295149e20fc092951e80ab001465b8cc30706050c3638aa900aa2f9413b86492356076c21c8a19026e0c1c7e291151902331c65c944b040e35a4692819f00ea025465f84bf295248ba04acaa9000a1b1c0a1805504ee330c5f28649196e0e0c21c8307198e35a423d88752356286488a944b033e076c09b8c810b62100c34a8101062e0a6c41f4055998616c40028cb7155207a42138cbf0bc6190434a91b3142a285c50c8a2123be4a944e4816b197210340469465062e320432f80951b8a015423d824d04a2331c43f80fd0e7651842888cc5113e32f43e8833319760a5408b4055998616c40028cb70706050c3638aa9085a331c43f94610a2232f43e88054885b1e942ef842b83f245e2206ccb90286100c36386b7198600144d387a5197a177c0a384cf190210342d88005196e0e0c0fc917082d7001465b91b3144227240f485b1085651946408f950ee202b40cf890d14ba211c0b5442b8cba001465b91b31436293c510893703d216c41c1814308061b1c554845f134e23744428cc5024a24340cf872910ae01d4051815b02120a8a213c1e9198616c40028cb70706100c2158a211392109c4d388dd110a1e5c3714427800a32dc2448427086613a418b442baa2254dc7878cb9197654ac6624427800a32dc2449465086632044d1831684bf5334332825e88432bb465b404f8386013a20fc1e9209101b6450879d00d9106e07186a51c122dec25189ee883322ec89143d987b241c41ee906887b30f641f69084850b0dfc1c08bb285030a0414281f086e30dc476680288827098432c809488230dc4372440f83d2094c1ab92d4880f0fec02541a58d2a06921f9cc8101022f921f2ccc3190232e41128cbc8797005c5f243bd8f1a1e040f843a788aa32da1c7ca15058103ae0fa80ea84d709ac732436f858a0dba1a2c005198a005c73542f385e6103a08fc92b023d08b6179822c86770c8406a8199139e012a17bc2f70f410c86200824f87de012a10dc589043647b4127431785863292025c00500950c2e2c692c0860f118c24489bf138e2904789945d14690c06324960328410bf6232935b137e519217ac44324090bbe43f8746858711fc02542c18d2e563a15cc1d708ca122437389bf138619c452091152be22332146c1e30519095e0dc825684f356bc13c42b1840a0e3a04ec6850139009e00f802685530f4424641478b2a051a149c765058505d63228174807f00fc14942978b2a277a112c595044909fe0fa832084e3264465f40c7802e32e2030c64504e210e4063849704fe0182146c28d0cd619a449f428d8d7621fc30f8ed484e3425c335815084cf0c0c1ca803084670ac4664422d890e35f20a6c3a30ac105260a691092176052483041df810a318a0e4c865080106ce444823282071c94081418389ca02d20abd21b24550486172908081a30bac06882ef2271040696b91a102e903c600b84211d8103861bb841d06e9034617a82ea81771fec2d2859901c237bc2cc8eb080a7005c656404f837a00a2025c94d194500de22d801708b1008e66080171ccd006600280230096011400c82650b96060a00cc2810046004c027801902020344078805326fe012c4bc82db0176005c00082670242314c7648eab1d72315c0d584cf0fb60a5c6ca8d910bf2211c01b40bb8176006401180d105b60a5c65c875b1901040632f810081770064078802300a6012c4bc937f01a2013c16d81b302ae004c14080bb0392333c1bf829719110726029804b12f2006416d81c90366055c35981df024233244dd941b099e4ec453141df86fe0a5c64041c999960dfc14b8c86817703c435982db26fe25e440c88170f2602ec53988c3108e219444b810103921f6c6538bed140633b20e4c27117ea280c67a41b382ae33045298f1314960824a0d8cf519da33643ed86c90cc2272a0abc15719de165466d41578b56166466b40d1803203c40118053079502ee67d87db19dd008e00c80f10046172435982810d8a0e4407c840701a21b7c342852d05e202ec1cd40f182ae23d2011c02305021b14359839101f203c42b2856114e61a14296852f05e2230c77c8897056a0e7415c828d05f205ec0b4871e81e31acc43288c32402077c539816302ee03c40c9c2f104a504862b380011d81008e01180f1024208b4191940e804700643e78fdd11ea0a041788023036629d443186af072203e40c986df204e48da0d9c86314ea) (ReplayFast.packedGroup 6 0x2ec073858f1d150bc6139818085b3171c06342a7913a21a41fb807e8303060418f83c084f703bc0b9804105e2094c33e87a68453174c06341e58356102a0e8c71f072504de1ef81368337197c1e88ffb04f63fe436c955505b24794153407f868e3c5c19e4079914219140eb869f06fe3ddc24486e72be601e403f89c1044e08a43e987d7120e25f4a1188be80b310e423086450d7a4b648d9819b0ea60c040e88229142a267c8fd805903c912e626c80c6896321c41cd447188e22974135440d8cde198499991b481fb03f4206417183e205c40d644af831e49ec0e0802886cf09847d84005800a0d9a03bc00500ed0066002801887cb00141f240b9800a02e2039c00500e510860028420883f001420f4307800a0c1a078c00501e108b6002822c850b00141424317800a0c5a05dc0050175008e002802281cf001407340c3800a030a1c6c005071912b60028b02895300144bf44a7800a21d224fc00512690b2e00282ca893b0014608449b800a4e02194c00506510676002819c84eb001413a4273800a09ca137c00504dd12660028e22892f00147124493800a398a248c005196d123e0028b0c891b0014584448b800a383a23fc0051c7111f60028e6088e7001461f4471800a399a237c00511e911b60028d3088d700146914469800a11f220dc0051cd90c462d1841a85ab0b5418880c088cf02a40634431856e48aa1f5c519018d0cce002833319790de644681f525650d7e05680c685f30d7c19e42e9a3be1ae445b8f9a8533589488242338d561e9a0f9c2e9018103ae14a8314817f001405f88e3004502fe0028001196e00b647080171986001447180eb0466031c14c80230d3200b4002812d08f6275c347825b03e60a24aba946d11c621d40dc80bf0986030400382c929b20a7c218402d800a1a6445a87d105a600b40604299800a03ac0968233116a0dec1bf80c1017e00b601682f8817f4d9c23d84c3110a0de454789d7017e0a24457829910d23cca1eac005002e008c2d58cc281d7005c5b5800507aa11e447081f5110a238c11988b5002e031c37180231986263c2d695110706285c5108a1b23be24dc52780eb0cbe1e5c1f58125197e0424a2c815b033e01d439440eb800a03ac3af8be487d711e40fa86c314921a243ec93f687ab00144ac801711c6008c47083ea84a307e40604233802e2374662413584a256a409a40c7818e08ca1a8c29507aa09f4200832506a1117622180810571116e0db888b04cd1166170828a880f18ac3429031080e400a119c00504650c763b782950639115e9b380c084ef001413b44538eb616bc99d430590ca222c18292008337078c32484390335113e0028d7c889b075c2cd948f2741106e0d5841a81830014060444b808201141a34449800a239c17c40038e2635745178a312452258c3bf80032609111e00282f888830d8419e443588ca1854244415589be0552218c793068d046608c8400885b07ac52d442783ce06ec10c4389800a0e220a2c75b028910368c3918d0a8a14f2203c3570b010fc6376957a87d70154656436f885e0efc1b743e387d60f8c8a243e5862e0b0c0008e288783001458a43a782e654641a343a5a5a6355c0d98075033e1d544b84389802e114418b43679cce3ff473041fda19207f488142f980e61b8c17c4333802e398a044c8f111ce39ac00b808881a3273c203409581a2025218ec3a50629085e2d485a7042d0c36304831c86130d9c1b2825882031a543208100803309cc00c8276860f09cc48c42f9874e39aa177c6f70dde0afe15f839a85c30adc1e083fa8537292c5338ca084e33ddcaa2848884af456436a90f684432a7401441b58a06281a03bc38d00ee269a0bac175211a4644278919482eb05d484584f3232505d627681b482d70fc48d841379e864aa43e7411990aa18fa07ec53d0a7e15048c440d38c9246b205ccf671cd502568448ac120d500be017880910064552017d1510ffa454a016c12d052a2a7c471847b073228a4261887506120c8c1b082f90619002e487800b1976001465b8cc710fe100c4d38317005a33145429593085229e45f286410c8e3c4c65f8cb92a6e0b040e28b6b01a60b6a016c02f197e239c016402f800a32dc948929b033e213c5f2400b801632fc3208005198e100c4d3802f291a02264738cc4805f002c0168cbe8017001465b8cc710fe100c4d3802f16d6022466180b901fa2f94005864908720064183837b0722025207eccc7000a00bc5b58089198632dc55489d1197203f43318a3514f23c4c61940fd8c8e022466185ab005e2dac0028cc710fe100c4d38511284e1f443ed8c791b1e32f205ccaa9198a22f4ac9869929ea2f944e88cb8811300bc5b58005198e21fc20189a71552239c662959317ca274437c8cb8805f001465b8cc710fe100c4d3802f198a1144ac9804b2c322f92017c8e700a900b602a8b6b0806330c0028cb70d8e2aa42f886410d2a46cc51089c9005e3204095928f086e31e422f881f134e221446e84a90fb233143718be510ea0c040dc81db257a067c1f280750cb6095c016863901720a7c41f402d998622143ec8cbd0b3223746628005196e32041bf8aa901121f4408c802d19761d542e495b28113196c09688dd110a2f7c46d82e10d0e56cc36d89f302ee17247a18f11068d00be6618005196e))) (q (ReplayFast.packedGroup 6 0xfc9688445252102460ba8149008e06d41028149008e02ac1ce809126160d0419d82c8807f05d40a48047032a131c985933f0de602dc0da8171073a101404880cd05ba00fa0dac1f9072d02de023933f016e06e41a0803f074e05bc1ef41958292011c0ca81b5192900be01782d722c21ff48b141b590de065e1fd88f908010656286817529da17fc81388ad02c505d6b0085d929da193c1d08174829353b43998f4309de193c0a481758756058e43182b0829313bc023873320e63d0ca7688630c9e230c45682b081ff0924125824d054503861a6834f23d903561df8cac819747ec52088cf119a1f4430e8611048e1a0c33940c98eb618a205dcb21088d02d619b936c812b0f6c49f89ed0fae1f4c01b866d114a26bc2528a2680e706e41e0407188ea0e54882406f857607e414a800305be0a4c170406b8b76031a032c269078100b601686130dc5018e0fc829880430e3488e4003864a000a00dc76f075d004e150839f03e1000e19e83bd0042018c0098065151e000c0b9817711c602d444a8213060e1004025400380260ef4032837500421bd438086fd03e20c0c16d833d066e03543c29339003605bc28f8bc9059e238c05d8002803701940108189077a07c43c2933900262a3c1bb83750dea1c0437e830305b60cf407780f5066e1b0c03180d511ae01ac05d8273020e197c00d8029057a10b4060900305ce3eaa00dc01b03ce1f54166406b91c6004a032c1f100261e0c1de833d01c2019416a836913ad0196380833d004203d414781f100ca0b42009c021077a1c0419e801300d63c94164406b819601ac37e87010dea07c414e846e80d701ac0108013077a1c0419e82c91d6e02d2035c0cb00d6004c0318021077a1bf438086f50dda0cf40f887730cae0cdc16480f51d6e137460e8895174101ae0f883a90dfa1c0437a80ff00420ef419e816306ea05cc009870105920af4060846f0ba20322009c1f1067a1bd438086fd053a0ea40108013003e018c06a83bd00d619f4037807108d20e341bb816308de1aa4385817500ca0f2403940718026006c0f7814908dd01ae2f780d503e21e0c3c2806b08d21b14a3f406b83e20cf41d486f50e021bf414e8021077a0ddc0b181610f4e11ba031c02101aa07c41de833d0092018c00f85ef032e0254037806b24460ca4168406f8e0203840b78377032611a2035c7010dfa07c437a833d00c6156c14e80710cea025400d8049032a17bc01080d50f0a0ef403784b30cae0524234838d06e60ddc0358163245e05d444993f6829304b413281d0812b1bd438086fd03e20cf403181970bde1e0c3618551053a1e1434888e300df01bc35a40718bf61c2a037c1bf05a1018e38086fd077a035419e804900420a3c1ba806305923adc038806f057a030436188850aaa531c04a88951e6503fe14e81f080c707c437e87010dea0a7403140cb875207c2031c1f107520cf402480d500420ef4380806308d211bc1de870100420a3c19e81f111de099413d82c903122da42e880c101930fc404a402181aa07c43c186fd0e021bd419e802101fe05241e981b5079e086c13c80490192072c06582612b4109e60f883f900e752c486980728437193410d41b5867a05241e980d5077a09e40da83768007442489591272202000c878427981fe0354471846884371afc354831a82930eb40f840ff83e20eb40f8833d07521c0437e86f5004203543c183bd07a611bc4eb83cf01fe0384b03836905aa22541ff82d081ff07c419e83a90e021bf437a802108de1e0c1de89d708f609d407f83c101aa1e141ba8c0d04360b340a490f1221244ac88082cf0a3e000c89341b583e2581c41f82d081ab1bf437a8701077a0cf40f880d500823adc070837506ee0aec211841d084a030490d830305b60bac20b827902e606d4142879084f31bf437a870101aa0ef40f8833d01c20dd415d8377083a0bac18182db066e03043c2858305060f041428279018716a42ce80c319c50a0e37e86f50dda1c041b181f101aa0ef419e80e106ea0aec14e830308de0cdc14182d084f309e48be82ed22750bae0f8857d05a103861d694c081ab0bac1de833d03e20bdc1fd80d508020384064c0490dfa1c0437a80c9051e0cdc8ce42f785a207c2175c89501690b4637e87010dea0a742234283877a07c406086ed067a0ca4a60816f06ea0ddc21183a90f4e195c33b8231077509e68b290bd22e645d4186917084431d2c141833d068e1e1c39084588243197c0e09232816b0c540608095812a0bdc175812120dd019644a80d4807f0d1c07c81f1019a2b1c0b9806505b600fc05a912922562004884403f80ca0b6c1a380f902e607c40668ac702860f4405a912921e24424405912729da0d8489290fb007e0b444b1898b070a121c88b40b583e20d1c06680f9158e019416d80f505020ca4110910d1f26203c05a912c84430ca4404880d1f02442c05ac8951126226c06a822080cb09e419f834701ea0ca43b7876d016a0194034889511260c842aa863e84f30d1c07c817303e2033456380f5050220dc1de827883e70c3c0f9427986c21fac1b282b704f2238403b80890832448219fc34701f253040b981f1019a2b1c14095a9067d05d60ba83ea87bb1a549944393a30a0f748c04243911e090a029c05308fd0c7e041808701cf0f041cc80c08177) (q (ReplayFast.packedGroup 6 0x13e44bd87d1099a161419940e983da0b5c3238329014e023c04d80751f0203bc0c3865f111235c42c4863d033e2afc266884709f21d540ab4055899a4b1c25c4019869606b2005c0230032015447080230032015400580888033008c0a08345001600640ca8141088e0d140118017022232fc34a86410806238432f888505b603a40c28461025646cc0608a15142e286c053829505520f0c18a899b23be293c21382ad019e045441f83d5076a067c20a81a328b100660a0834500460064470800a8283008c0a08217032905060118017022232fc34a86410326050412e86208283008c00b8111197e067c0a0819502be03e4112c90d0526211c25083b8828319040a0415f802e044465f80230d2a19040af8193830a509c185415f833e005c0888cbf004606749e982d703d209748e0411183261ac42018225032a194c94d815f00962374948886300ee0f1c08884690725044612e81e90222098ca2142258326008c10bc8e70031064e01183450016064c0ca88e10031064e01183450016111c0e28193030a1184470961910d60b6c0ce83c505820acc060419384ba1d62005c175150a29ec00b84510015057e20184370866030402580a7052a0714213883e81d307a412e80e88223029c8e0410183d204b412940e988f604b412c40d184e212243058a6e81931b0416d821702b60424068863d099a032425c40d786fa117203fc1b5019e48aa006c54d0a921c5c24a800c80b30a540af807e80330b6c02a8649002e00641a29421142a285c52089bd150a05d4088819d003a035c06d805881af1e7434c854d2aba103419987ef030901661a29421142a29045428175110a04440ce879d002e01cc50d8a4f142e26f407480750602067c0b186c703f6064c19980270942089465f81010be6016402580d7030a0a6444f847b0182236c1bf9348844b420c435844683271fbc09882f0822310e41a2807301d201d4180819f0d8e076c0fd80f905ee0c0c199824b044a030414c8388803301540398307061a0e440d88323062e06140968391068e0814363801703f623740ba80190222060465f844b10c648040c943178f960c2a186c2db0c92005c0ce801d02760c34510430f82120602186c43903b6034c0cf801711ba4a440058101197d0c1e16d80550d8e100c00b80f9003a0c1c46e8076860f0c1c025848110fe0c2e46e8174860f192407c819d0276288400b83d111ba002a181c03f031604b413942f7859a04c401f4055802e0152176c13f25990bae0638c190501045e14a8117036a033c44e42e7897216020a1c1432bfd02ce0a180b285c3050c2ed42df82862b12057c143015d0b760a1832e84eb050c13a4277828609da137c14304dd062e0c583c0830f061c1e0418983120f02125c24b0781092612483c0813f027c1e0422984520f02055c0ab0781024e04983c085af119c1e040f981f20f0207bc0f707810b562e683c085a3172c1e042cd8b720f02164c5c307810b0e2e083c082db05b41e0417782ee0f020b0c161078105e60bc83c0857b17541e0416982d20f020bdc17b078105f60be83c082e705cc1e0413182620f02096c12d0781099613283c085530e641e0412982520f02077c0ef078103d607a83c082df05bc1e0408f811e0f0212ec25d0781026e04d83c08247048c1e0416582ca0f0214ec6a31ef50a660fc8350829322240a442938c820f72013c697061500960128026827b191409e40b9918a02e2059c4e501650a3e27284c8850b139426240c78a3a031a141c515018d0a0628b80c684f716cc06342798b7a031a134c509018d093e25b80c6849b12ec063424b8b92031a124c5bf018d027e04f80c6848f13fc06342358eda031a055c0ab018d029605280c6843712f406341f18ec6031a0f7c505018d073e3b480c6839b143c06341cb8a26031a049c093018d025e04b80c68147028c06341b989ba031a0dac65b018d067623e8017197506561e58472830b2c7c2364175975e106a0b8c48d002e2a9a0b1c48f002e2aaa018c281006105260fa835c81d3508432481db08724ae2070c439150a076c9a940dd89be4c6205fc379017d03463158f52819f1dc406340cd818e17441e040c38f3a163c29186a5114225ac31d82352c2102de19b8562815b173c06340a7814e0f02054c8e916420d1422a804a81231714063403f830a0f0200fc047007e007c3998f4309de41cc94d80ad04c500be1f1802f07c2435a00fc047003e06343979291192900be1f190e2803f00fc00f929b0bb200bc33b8687118500be01f801f005e082c200402f807e011c00f929b098a02b42868097065253b407480c1065222247a887e10801007e01f94ed003e0eac1d085d90ca6058a00fc03f29da011c03a80b7003e033405480ad07820e5ca3d80c1035a48041ca834f0692038416d80c3012200bc8a783ed2335033601f933f0d62180c0ec80d0816f011c28484c70dde0aa4025401f816e011c1cb801f03f2438200fc047072e007c102803f09fe03340e7820b0d6217fc0ce80dd0f15033627f8047072e00fc1e0920100ea0c8c0d694c1019e16041f78091862e0b0c24c84971e5211ac207826107c900fe0238149007e024464a872f039a093a05bc32302e102460ba814929da024405b8171019a05bc19583bb018103360a48175016e06e41a340b78122) (ReplayFast.packedGroup 6 0x10a41a288e705b6002401f80db01f203d4077819d003a1a5c94e813b0a2251441998a170fa219b42c189bd0dca1534298809d0376066440082b507ae012a004c01f0c1a004c248800b00a64b4c011861d08520d1447382db04ba0614053819f0b121b4450a8a412872185c199889f059a09240ce93d3197e070c9bf800914010016010801300e6007c011816302e2005c34d80010842061403280050c1a07740f181e1047a54c40298a15142e029c8fd8a410ea2067c11c80db017a00fc003847702ea539c08e834511ce127c24d82cd0236067449480e511fd001e444808b1e920c6415d81b30c0208840a7804a800b007c0118001030a1a6c32f801300e600142c486cf142a47ec9fc845f000e07b496988890116029c0bb81b71e920c6415d803b0365001e00f80230002061400b869b000a16243678a1523f64fe422f8a1b149e0194210865f0042004c03986b700ee221447088dd05b60d142238007033e0714aaf826b08e2178c4868847116e22ec44e86730eaa14ec408819d0ade0b3419940078cbe109c9da883f03d60a7c14a8006800b007c00b80230002061434d8021002601cc01f80db01f206740748333000a1b3caaf8a15033e47ec05393f900ee026c46e82db2aba0d12074c65f011e285450b91fb0ea24fe4196845f033e029c03b87f726a21a2c4eb40a78cbe48ca04dc65f11c248cc03b408f95460b0425c82db046a031a032c01f002e008c000818508420084009807300ca3f84997823f0b12191c8fd803f142a03e40ce8005058212e42c287ed05b5019600f80230002061432f8021002601cc0e9860d03c654c40298a15111247ec10c8af103fe067c18c845f07ce06cc0db8f4901b60aec01f803b818218044188347067a2544390803b07d209b425c82148043004c039801f00460424098812d030a008496980530016078c2488fe10b12001407c818a8043007c0968185026204a4091801300e605840b6802302120814010804f00ca005c13591b30c82285499791fb03c607fc029845f11122bc47a4816b05f101960cf8023092232fc00591b3121a014c50a88471112545c0d9817508ee2e7446e84851e92111c30082208043197c102821900ca07b4010849080cb005c0118219277a074c0f3932f1fc200a43238005049a0a0201ec2ef26f100c6199802f89723b0a010c00b00a5007e0098065003e067401080cd057a0b0c19982db0cb2238c969817500a64ebcab881848043007c0ce806500263ec433e88e325a64704477802f0202107c16d85a1004100be03280cd1f621ab41a286930cfa0f7c00f819d0cb2004c47192d311de05d4029810105b606143ce82ab0096470431c821303820baa00fc06505a22502009c0a70026012c00f817b00f9007e00f802f00ca2502017c01f0026012c053802300fa0b5c04d80a702f205bc107802f1e323efa017c02f068e16ac1d182da803f004c00f802300ca3ec43568446803f0674009804b014e030416b859f003e10f4018803d0136029c0bc820f076600bc198923701f900f603e804a8063004c02580a702de01f200fc19d0026012c16b8491025e09ac00f937f088d007e00f84468027029c06082d7013601d40098491007a01940bc816502f605bc01186472a622864952808f033a03a4b258a010dd61bbc395803081d3167c135828527a6128c11b90b4811f191c04783330a564f342c092b105b5023e34d897b1f5e1d6c250814d05b500f60098491014e030416b807501d2008c323953114324a943ac826b011e05cc01e82d5059a0b6c51f8492807b067401e93d3094608dc852408f85ae03a400980230eb2026c047811104d5023e07480230026124410282d7011e16ac2c982db066604c49e6408f811e026c03980f9030e429c0918237005206ec8674111833a0a146bc40e980260b5c32c8111025618e4105822301d23ec41ef81370cf21aac1358581033a162c24940e985ae029c06080e90026124415e82c305a20b6c249819d0a360502095c01305ae029c06080e9092201d409582bd05860b4416d8493033a498c0a0c07504d62bd411b8ad682573ec41ef86ab04d6067447782db2c362bd2088c2d700ea04240b481311f620f7c24986ab04d612ac0ce4013811e026c102801300ca04440f4812d03a1044600980650cb204ac430811082570b5c05380c100260194074801700ea067c0e28cbf11de0b6c57a8115833a0b44119411191c611a4039883481d31d6c06ac8ef05b5004e047809b040a004c01495a9040a026c0478013005206ec0058053002e03541fc80a707fa1cc4986868d0bde07b4011832907a2030416b81fb02f205940bd816f0422090c074837f05b64cc41338a61107a0832074c0c101d20b6c088859f033a0e8c52b4111a15243748b68035076d03a63fd85ab0eb609b48be40138016014c0f680230652029c06082d7013603a40bc816502f605bc10782110222004c16d85ab0eb6400c8be888902fe08c2009c1110046005c1918a250362004c1d18a01033a59242cf95b9197d0446011801701820dfc16d8323144a06c400983a314020674b24859f197e128c243918681d3029c060812301d20dec1bf82db01de061c191882d036103a616b80a70182008c00580530246005c5758cbf2366286495286950c8e01d4074839502fa0b6c2d5875b05a6)))) (q (q (ReplayFast.packedGroup 6 0x239c16d85b10d96288449b800102ba09d406d8d57033e089202bc6c7000a014c0058491000211b40f1803f0916013c20d8a4d16c643f41a28647033a015ca1480f080af093c9bf404f8d3600144708289110a0b6c4d68be1066628543fb91fb2cee275a01fc0530d8e002c248800108da078c0028275040a197c3ac95a9004a1904a149563265e106c22f81090226221419987f713ae1a2c45788b101ba0f3c204828a8057191c6d584a3108e13ec3aa81b2804f3d0c0158c94803f12e4124858480274d9c029401189520612001c005032a000c00880230c92009443580130666007c24889930002285c1398073026226f40c08189000e036c07c85890592067c0ce82db2522420c1a284a10f3a152a00fc003004a004c19986510bd200440028195040a002c029807300de0304221802705b60dfc881801f017e09ca00fc1950886002c0298023040a05d4237801f252218540e3803e804f04c403982c9004209cc0c44025997e005c1354013800a065400880230c9200940ce8efb142e26f4009817511ba0d1402784a1004e1e7447082da809f004c0ba88dd068a00440118005032a1924012819d1df6286c527858d10d619443028f15033e19ec47082db0f3a013c02991eb2455013e002819500461924005849124fa039c00340138022008c00281950c9200940ce8efb143244544358651040a004c250963b0c0a0d140cf81c7045e0b6c1ca831d000e0304248844300164a14029803f82920612009c011004600140ca8649004a067477d8a19254a285c4de8a150b1a009c3c98013007e566444f88a1204e0d1201fc7d10fb60b6c0398235045220da009c4cf0025009600281950022008c32480f30942093c2c984cf00264a9450c9316802713d427b8755010e004c0604011800600140ca88e30cae05d40088491197e23bc43588e905b61f8c1a288bd094200a41ef8265030a00fc0ce824f0c9600941999439054a165426789db00a62cac27a403f8006004465f88e302ea23bc16d88e9068a0a4419980258022238c0018cbf02ea124447782db040a23a41a2802907be09940c284a9117a21ac3f19615038e06fc0028195004a104406087d108860dfc265402985860b4419982910339004647181750006005c135961510d623a40e387e3017200442c480cd057a0b0c168819d066600140ca864b094205d401280c1095a021c4ee4011840a000c00b826b2c2a00a447483450d4e067c03988e3000a06541ef803f04ca036c077818500220abc22f838d058a07dc4c74029824604a4157402580e600140ca83b1063a004c9bc805305b6033c07c82f7009d000e0028195040a17c43228025092206ac03980070052238c060817507620a5413e88e900a6000c1a28a4d056e06140cb8265025a03d40c04029892201cc00281950356191400380290073238c0ba4029800a06543228491035601cc003802901a9001e0ca80230002001c0c2827301b60c3c5684029892200140ca81ab00520614210805700c2019406682d100720672032c657092201cc002819503561a8432285e311d200fc05c80db01f229140ce84a1094625ac14084b906650186002819509221aec084816102da4cd44748957068a02e48ef89e7002a1774290819d094259a202bc005032a23a41a28057021204c499a833312ae0ba408a405780e600140ca81ab0c8a06040c480db01f2033452284a3033900a60398005032a09940968181031203e42c480cd028a0672012c0050052008c471817511de0b6c00b819500e60094029803b030a099409688e9031222f406682c3009f0a94199403b80a6238c0ba819500c200ce4748344804b01cc2f880050052008c471817511de0b6c00b8195040a058c0b8888911d201bc1a280c108860dfc83e8087019a45c40128265030a12a4af987ff00f1009641a81fd0312062c1b48025202d00a600281950c8a08143638695001646cc0298a19144244544e4806f00e60304221801d003e00840c2827303ae015c9028235223100860a4847503ea03d422d401f85b60dfc881848904e6117c237849d03ea0c1200ec0730016014c1028005001220d4139812d0292188caba80f5053e1102009c2a901d50026011845f08f611dc0c2805303c6002c36690470921001e00091d9030900160098073003e081400284910016014c9698889014e09740c2800708be12a40458f49173a237418c81990c020b1422381b30242007411040078026007c00284910016014c053888900e60814004817508ee022c7a4800703320b1407a801d81de00a2004c013003e0014248800b00a64b4c12e8185014e067c44481ed0cbe00840398023040a002400e803f00660b6c01d83330d820b34124819d18664f4c50a8cbf23f61f9c2aa8241009e15ec10f80d88077162400f802328721f6c50a86ff0582092c0ce40338026007c248800b00a6029c0cf802305aa08a4473819d27a6111ca788cbe803b0024009801f000a1244005805325a609740c280a70042008c0b1817101b605dc07c80f5033a1a5c00e83330b1a148c08386cf142a285c8fd8a412a2e57dc4de824123aa1534338822700661c5c46688790a0100760cf84910cbe08140478a152bee1f443728585037a12e49e98cbe8013004c00f80050922002c02980a703da197c010807300460814306861b0c3a) (q (ReplayFast.packedGroup 6 0x2a44748025068a190c22a93fb0096276c2098147018100f62c481950032008c10280050ad223bc2da82db033a0154248805703d20984099813f0e3e094c369868d00c203041c081d5007a009468c837080c300640118195040a104c02fc8e9088d015e0ca84910d4a00b4029816302e200140c2842126b60174526809480ab006401188ef05b616240ca802d00a623140028463070601540c2846905fa018c0604055832a001400c802311de0b6c1c185b5033a15a42c48053040a07a41308133027e1c7c12986d30d1a00f41b885871a32133401284a30c86010c883825128ca4a9c2294043808e01440c7403d832a006401190e504c207a411d830906b20dac87f82572172031402f811f1ba100b60ca801900460014016803d033a23bc16d80430b6a0cccb0981530309010e00c8023032a00f40ce88ef05b61aac0168889000a0d9c0c29613066614ac02184b91c4e47bca2a836d1e91010e0ca8019004623a4021864301760092021c1950032008c002802d118a00f40ce86ab06ce061447782db2c260ccc35f8659111207b41c18017002216bc203863d099a010c060804991d20814024404391de0b6c2d78383010a1d6c229929513b604244f295f6807b006401188ef032a0064011804311d20d1401e866f005a22240f686590d7e001416d85a9008a1e74199805507be355c7c68025033e18f468e84b880ab065400c8023005a0b6c0228333008623a41a2879d000a16a41c18537118a005c44481ed040a196435f82610022101c31e84b900920304042875b03be20641078b2514a600944f1864300a901260378446808700f43388019004600b42c4803f05b60114199804300d501160ca8005070600640248022807b00b40ca80190046001401e803f05b60e0c022804f80d60ccc024c4e7006501160168019004600f401f8589002e23a445e80438daa0b6c0ca8019004623a41a2879d1aae067c02180250c860e94423856a808723a405d403f803223bc011403d8032008c06a81950032008c47483450d4600b40f682050cb200141c185a90f3a139c199803d04c21d1417f862f0dc2010c09a8446807b0654002802d07060064011801711d222f41a288c511121aec32c81850022032c14d402d832a0064011888903da196435f80050922054c0c28421005a0ccc0548025007a0674022806b097200fc31e845f0d0a3d242bf836d0b0101160ca801900461244002803d033a038c47782db015200940a98421040a07549ff80c1008301bc025403f91de0b6c2d480e30d421aec474834501721e74065894f13da299c93387230a9500f60ca801900461244016833311de0b6c05480250d42054c21081850d76081400286ab0a5605542da88e9068a02e422a804b00de030401e845f28aa032c26684b913b602142d7875b0c8613e201ec88903da022c1b7888b016d00b60ca80190046054c2108185000a23bc16d893d006500660ca80050d8e0064016803d04ea4b4c0c281750d8e014c1c6800b03c6097c43f8421237e16c405c88e705b500f601e86c700021244005805303d21b1400c847505da04fc344868d0456037401f865f1112029c04593670c7a0c641e684b9089206cc377826c807f00f436380010922002c02982ed045600640908334807b1b1c00084910016014c002802d02ea0ccc23a81e90d8a0064102865f1112029c0459367085e06dc1008199063203041568025066a06cc1be91b3038201243aa8a19009606441e6844912ee10f40cd82150dfa0b6c3fc82fb06a61f6c0a5402d840a1b1c46e803d00021244005802d00a500f60c2803d000a1b1c13a801925a500f63638053001612440f1803f009d00d63e887f711a60cca015c491084250c200cc057040a1b1c002865f1112006401294f1009600ac13a8d5700fa06f40e18b9d09fa48341e682cb036600f4b1d402b80ae006401294f10056083c948834500020e24248402b80ae006401282050685006602b820500320d140158035008200b4363846e808300d402b8019068a00ac0f6820508a2012c0a484750082116a01ac00500ae00641a2802b0c823eb450d8a4f1112197c36382751aae067c0219489121a012c4238329036600d411a876f106216b40598f8d153900d61a2888905b616c41c1812480571904444865f040a1b1c0028491000236fc8d9846d04ea10840258a171436355c3a88a4f033e0cb44868293286201bc06d88470942067406081b32a0e0b6c2d883810249006634a864100ae222403a82050d8e001447382db0b621b2c50c92a5006a00ac0ce86b307220064248800100c209d41c08d57089e01bc0ec84fc803301d402b80050d8e239c16d85b10c821a543658a19254a00d4015819d0722288449b88890cbe07b41c1815b02ba042406d8225033e355c13a86c5003201940338069153a58fc6108865073500660228019089500d636386410d2a001447382db0b621b2c510893714324a9450a80571112197c0f68075012e0d7c05180c1070200d4413849102b60424032818510a6237419981750c660322032c1ed040a11d415140358d8e239c16d800506be03041c080a3012e190434a85b10d96288449b88b500ae07b403a8205033a0184248815b02ba042406d80bd044a067c01a8d5701da09d449080ff04b626c422f808d006d018636386410d2a) (ReplayFast.packedGroup 6 0x9a478f8038801f238c06a8175000a178c18880c3001d00a647180d5003205d4102800503f602442da82dd066601bc1528052802b238c24880d508aa012c35381751142006401e8205000a00ec0838015108e21ac0128645035607942b592fb030a1e4c3ce81db033a014c9b68148802b124401e80190076041c22a804b000a07ec01487e3004a005418882dd033a0a5493b8118802b238c0ba88a109221a9c01e80190076041c01487e3004a005400281ab08aa012c32b86bf007e0014248803d003200ec08380290fc6009432285e311c603540ba88a10cae1fec141922b099a12e4029849f13b100fe00281fb019e224c060927704fe02bc02994df153a10ec7b4403b81aa00140fd85a90b5e16740ce8333046614ac25c933d04dd00a625088e30d4e006432b803d02ea00140fd80292456014c0ed8a4d030a00ec012864503564b7c593403b800a07ec00c8029008e238c06a8455009605d435f82052c2a06fc5588039048e086c127819d05220ccc2c085eb0a620a1a01cc2dd02860a540fc806703e500a602394ff039a050c4498b308033195c06a87fb11c605d435f8205007223a41a28019004a1aa401486d704ca05bc0c2803b09221154526804b00a621acb0a8b67007e1f8a01dc0050cae238c0ba80d5007223a41a28019004a00a435486d702de00f43fd86bf040a1144025886b2c2a1f8c01d824f0c9603840298b67007f01bc081403b8032009432b88e302ea035401c88e9068a00a435486d708a2012c43587e32c2a05e40b781650ff6067417194ed05220a8415882a7066614c431b85808033238c0ba803911d20d1406a8657007a00142f18645007e010c04f80ab0126030401d804d06fe110c15c818504ca1b5c1198679033a011400c8052809b0d1401f869f11c605d445080d5040a0054132812d046607440ce86390bd60a0c199875500d900560028491035619142f1803d11c605d435d81850842075c1018945128e19cc3a880150a42574c0ce80db2cd1011606a879d007a238c0ba800508860dfc15c818502a22a142668a77025a16045278b85066500ee01c8043013e23a422385f10cae0814a7f803b1e86325437586ed0dde21a42188f328077010c01c82470be253fc25088e9068a00fc34f80050c8a195c01e80d511c605d4119826502ca06148f78333007648ac42381e50bea1244a1c89fe8077238c1a28175000a07ec029803b149a1242021c03911d20d1401f85f100860674355823304ca05bc022855f0ac6011c395828e808b06141a2869f0bc6238c0ba88a101aa148429583330fb6133c2ca857112ba27ec2108a7708ca515a021c03911d20d1401f869f000a19142f880d511c605d429b879d094616844ca8333008601143e88073026245ec2c18585100a14842668964808b00e4474853701aa1fec2d083450f3a128c01f85f10086465c788844711c6195c10291990f02011415b95ad04ca48ac234838d23210116251803f202a0352021c047050900fe06a88e302ea033416882c3033a2654199403d80ea00e400280810182020c03a80cf03f200f4474834508aa03ac025403d800a0204060807501aa238c0ba8491070623a42488005068a22f4228816700960ec4029403991d20d14001802d809611542288490803309940968b86801f01ac19940058032008c01c81950032008c00288c5005a014c43f803d001e23bc355809105b60d9c0c2838d07ea0ccc25c8e2723de1f4408488d1043a55ca007c03d0032008c0ce8043007e02b403582db0666003c0228490801f065400c8023005a014c0ce803d008600fc05682db00d60ccc026818504c207a410286590266015422f8355001e028c257805e80ab065400c8023033a1a9400280e3007a010c01f80ad05b600b4029806b066601340c2826103d2148c43f816302e24a7425a94610c1e13542698109021a253c4f682531f0a153410f84a10e2e1e544b59267114a067c3828327004901360ca800503c627f4b0984908087065400c8023000a16a406a403f832a0064011802d00a623140028043030a11a41c6803f05b6013403080a9092101360ca80190046067402188c5005a0e34234803f05b6061402980050cb200f41fa833309724d6c49780250d3a01548bc804d09220bf4128404da9a2038c03a828105d601348594055832a06140168053000a0e0c248842127fa038c49f895700ba19b44de93f0808700f40ca80190046081432c86bf03d209841b386e11f1a19f4356844725aa104c1ab8369018204cc09c80b1095e08d40e78230807b065400c8023000a00f402a826107be2504012819d0946168c89280430509015601e81950032008c0168053118a00140c28469071a23bc16d85af00aa067402b806185fa0e0c21580c080ab00f4462802d08d20e340ca80050032008c02a833311de0b6c2d7818500a61aac030828d099a389c8f787d106b601748bc8383092101860ca80190046190c012918300bd01560ca8019004600b40298185118a0e3400284cf0b2e044cab9895b12be23bc4fd8a7b14b20b6a01ec1950032008c002803d0666015403081852c260352030c055032a0064011803d066600b40298205000a23bc16d9279086e10cc06084130095015601e83330b1200b402a803f05b501560ca8019004612440298205000a056423681e904c2))) (q (q (ReplayFast.packedGroup 6 0x2854104868d0cfa11d425381f5040a13340dc833925d615dc0ce8109049a2e1c13b824b01ee157a006c00f0002002c02987d10fb64dec0ba4007801e008c00280070b124c5c50a820904f20ccc16c819d0a461a5c50b81fb045209dc000800b00a6003422f801104aa2e1c412821f02122a0406f857302ea231c2b6400d801e008c00280070b124c5c50a8279066607ec114827705b20674000800b00a6345c0c28475170e12740388f870212087c1be8831105a4f7c06f911f224222e43864007801e008c002800702120e54006818503ae004412291fb142a508404440118002005c4708010801b003c000800b00a6008c00281fb025a11d409f82770666166c88484832239001e018800f0002002c0298023000a07ec00382770b362e1c9f68184800f0e5400780010016014c102800503f6001c13981f508ea003418180f5054606e46ad400d813e024c1514007872a003c000800b00a6005c00280230c922e1c0c4818500ea02ac0eb80c1088602841038699287a0d1446f80108003003c011800503f6124434d8001030a09cc2108ad102120034013802905b60e5400381a90356012c012802f066611340c4807501560284060843b00a608d45b34029804e0034007802309220014000818515a204244c986490ff600cc014813d0226009419984b90b0a160401a852b08de0674948819f005500ce013800d001e008c24880050002061456881090b4a16640ce83330a560b9a014c027001a003c0118491000a00040c28ad1021207ec139869b040a3e347c78073221206240c38075013e02ac07780a1018208b490882e5224e014c87881f103de0b1c3934027801a003c0028023092200040c2928908be07ec1398037033e06a40d5804b004a009c3fd85ab00520674303834508de1e744428651225205fc6d040278922001401b81a70342003400780230002061456881fb04e6058c0b882db072a009c91a85ad1f060b748848989059e0e1a013c49105b60e54002803703520034007802300020614568810903f609cc0c380f9033a167c884838b131a26249039229288e440448e810522521e3c878400d800a12440068027006e067c0d481ab0066012c01282db05aa21ac00190832a32100201bc00f004600040c2869b000a01ec18f8006806700cc3fd8589001e008c002899314324a94324819f035206ac0258025006e0304043875b170213ea01bc005035600940d4804b033e0aa4001817300b60162019c00f004600144c98a19254a0b341998d9101820aa400381ab00520092003c00f004600040c2869b000a19240fd8099000d00a6002819f0352576c0254027801a00140078023092200040c281d71326286488a9217027a049c0cf80250096009c3fd95db05bd009e002800f00461244000818515a2043c085817102c6075c00689931432445490b8579131a044c199924f010607ec13982db0b6e067447d82f3070e0b3c16e883120c50036007802309220014000818515a2003416d822904f2044c199400d8b12003c0118491000a00040c28ad10212264c50b89bd0d3619240b88027005204f401a8113021e042c19984b904f6161c0ce85210056038c0d081a7001900a6013800f000a008c2488001030a1a6c1258249033a0ccc46e834508aa55740258003046e0262013c175005206d401340298b12003c0118491000a00040c28ad10212075c4c98a1b149e285c4de8a15148208248fd8a190d36192435b816302e237fc09e810f02160ccc25c827b033a00ac07181a10352069c2bc8903001a26bc920866d0a42199c01b93910b0e1e7430f87d1053a204443c870f10a1009e0078005004612440008185251201dc0ba87fb0b12075c4c98a150496092425680b900e6006406095150096000c43281cb2455006606782bb01560c4a00ac2ed027e396a009d3670309003e002800f0026110c060801901aa0e0c4718175002e23a445e81670092014a009c01901aa003c1c188e302ea001400b801511d222f40b38053002607ec56d8033059e0b72009c8e9088e006406a800f0706238c0ba8005002e005447488bd02ce014c0fd8027033a08cc13781f5007a081400980c10886034422f81b7111600ec08380b50291004e00c800503f6238c00a88e9004e0674119826f01aa003c1c18175002e22f40b38012804f006406a800f0706238c0ba8005002e005447488bd02ce014c1a286570a6e16a427383330972017c01484430182033c03f80c705062d9c0c680a5004d00a600c80d5001e0e0c4718175000a005c00a88e9117a059c02988890cae00f435f82b9203e4ad40c2401580320354007838311c605d400a819d009e006406a800f0706238c0ba8205000a341c0298029018200cc01cc43f008100ce00788e302ea006406a8383007a001415c8457030900a600788e302ea006406a8383000a341c02980150ff60b8406b81850daa314200ac01901aa003c1c188e302ea001404885b51a0e0ccc02996130fb6061414b8456801f00cc47180d5092200640ba80051142115402580150b1200a401c819d0f3a038c007802510d658543f18291033e1284199854b00d623544f8403991c603543fd8175000a02442da8333093e0a9402983b101820e0414b402991c6115402581751142006432b800503f600a40ce800f004a1aa48f8886b0fc6) (ReplayFast.packedGroup 4 0x3600280010182110c0038087001e008c0fd804b034a0094328802d068a1ac4948886326fe1114a568051246e060c1ec40098002002402588dd1f4d002600280010886001c043800f0016014c011864900121b340508a19030a25dc0fa847911c2263c16d82ad06fe138a004c00f00461a6434b8695068a067401288a90961001e0078001000a008c32481fb000e0b6c006818504e600241998599262e2854a1c817500220054060837f00e64424125819d0d2e007446e8446802b004400780010016014c15480188023001c16d8009066600340c28001001e008c0028599262e2854a1c8175144224dc0058053002e07ec1c18853006a01d41f98f7507620a22004c00f004600140fd800d04e6001c16d80110b6200041c18649030a075c9f58a19222a1e7c060801504f6067434b81f9003e002441a401f801e000400382db0706001400680230c9206140eb93eb143244543cf80c10016014c1028175007210d200ac1f92211004625c800d030a001c16d8001001e008c0988249003e16043e887f70a5605d40ce95f7071d003600780010016014c00281fb001a0ccc25c8c51002a09dc124400d801e00140fd80010016014c24e868903ea1b140da800d111218f2006c00705b6003c00281fb0002002c029849d0d1e00340118599262e)) (q (ReplayFast.packedGroup 3 0x2c02982051112000c328929126fe218c91594f300a228043b282be80070044004800f0002002c02988890046001c00682db1866285c8ef800503f60094001843f00960a544328117032e07240ce805101f60ee2008c00f001200040058053000a075c0094003801e008c003800d05b630cc50c91150b560014324924f040e034c03a81af0006012a006c449001e0004005805300360026002800f0046000400380c100220b6c006800902ea110c043800b00a6005c324820503f6239c1a288bd0d323eb40508a1514320614520911505ea185c22f8395004209dc41a4011810e30cc2d5875b14324a9488a926d05e9) (ReplayFast.packedGroup 0 0x18345001e0024000800b00a60814037802c80070024003800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44548 : (runProg 6 (evenMask 217) (s44548,get4 s44548 0) p44548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h22 h29 h30 h64 h78 h87 h92 h93 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s44548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2844,Z6468,(R u1 Z3 1)⟩,⟨(R Z586 u16 16),Z3708,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4935,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2203,(R Z5501 u22 22),Z2203,Z2203⟩⟩,⟨⟨Z158,(R u43 Z3019 43),Z6824,Z158⟩,⟨(R u113 (R u65 Z866 65) 113),Z3985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1626 30),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2320 109),(R (R Z5727 u29 29) u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z296,Z3322,(R Z7326 u16 16),Z296⟩,⟨Z1019,(R (R Z4469 u29 29) u93 93),Z1019,Z1019⟩,⟨Z1869,(R Z5192 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2517 113),(R Z5968 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z400,Z3521,(R Z7689 u92 92),Z400⟩,⟨Z1220,(R (R Z4788 u29 29) u93 93),Z1220,Z1220⟩,⟨Z2044,(R (R Z5365 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u113 Z2708 113),(R Z6246 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z2871 128),(R Z6548 u92 92),(R u65 Z29 65)⟩,⟨(R u45 Z622 45),Z3764,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1400,(R Z4964 u22 22),Z1400,Z1400⟩,⟨(R u107 Z2226 107),Z5608,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z181,(R u45 Z3108 45),(R Z6920 u16 16),Z181⟩,⟨Z927,(R Z4142 u78 78),Z927,Z927⟩,⟨Z1731,(R Z5115 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2336 45),(R (R Z5748 u29 29) u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z328,Z3376,(R Z7373 u16 16),Z328⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z4530 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1890,(R (R Z5236 u29 29) u93 93),Z1890,Z1890⟩,⟨(R u113 Z2549 113),Z6024,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z460,Z3581,Z460,Z460⟩,⟨Z1238,(R Z4809 u22 22),Z1238,Z1238⟩,⟨Z2061,Z5390,Z2061,Z2061⟩,⟨(R Z2756 u22 22),Z6302,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2934 113),Z6660,(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z3814,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1427,(R (R Z5003 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u43 Z2243 43),(R (R Z5657 u29 29) u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u1 Z201 1),(R u128 Z3195 128),(R Z7135 u92 92),(R u1 Z201 1)⟩,⟨Z970,(R Z4194 u22 22),Z970,Z970⟩,⟨Z1774,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5774,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z348,Z3415,Z7442,Z348⟩,⟨Z1144,(R (R Z4550 u29 29) u93 93),Z1144,Z1144⟩,⟨Z1959,(R (R Z5267 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u49 Z2590 49),Z6092,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z3615,Z499,Z499⟩,⟨Z1284,(R (R Z4857 u29 29) u93 93),Z1284,Z1284⟩,⟨Z2084,(R Z5435 u22 22),Z2084,Z2084⟩,⟨Z2779,Z6376,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z2983 124),(R Z6773 u16 16),(R u1 Z104 1)⟩,⟨Z810,Z3861,Z810,Z810⟩,⟨Z1578,Z5043,Z1578,Z1578⟩,⟨(R u45 Z2299 45),(R (R Z5709 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z258,(R u128 (R u124 Z3295 124) 128),Z7246,Z258⟩,⟨Z998,(R (R Z4270 u29 29) u93 93),Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z5164 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),Z5819,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z381,Z3488,Z7553,Z381⟩,⟨(R u87 Z1187 87),(R Z4733 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1992,Z5340,Z1992,Z1992⟩,⟨(R Z2652 u60 60),Z6180,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u43 Z530 43),Z3656,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1318 30),(R Z4908 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2101,(R (R (R Z5459 u22 22) u29 29) u93 93),Z2101,Z2101⟩,⟨(R Z2810 u23 23),Z6424,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2852,Z6476,(R u1 Z9 1)⟩,⟨(R Z591 u16 16),Z3716,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1365,Z4942,Z1365,Z1365⟩,⟨(R u43 Z2212 43),Z5588,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z162,(R u124 (R u107 Z3035 107) 124),(R Z6843 u92 92),Z162⟩,⟨Z883,(R (R Z4006 u29 29) u93 93),Z883,Z883⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5083 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z5732 u29 29) u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z300,Z3327,(R Z7337 u16 16),Z300⟩,⟨Z1028,(R (R Z4513 u29 29) u93 93),Z1028,Z1028⟩,⟨Z1876,Z5202,Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z5984,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z404,Z3545,(R Z7750 u92 92),Z404⟩,⟨(R (R Z1224 u22 22) u23 23),Z4794,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2049,(R (R Z5369 u29 29) u93 93),Z2049,Z2049⟩,⟨(R u113 Z2718 113),(R Z6264 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2878,(R Z6560 u92 92),(R u65 Z34 65)⟩,⟨(R u45 Z633 45),Z3771,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1408 u92 92),Z4981,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2230 107),Z5612,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,(R u109 Z3134 109),Z6976,Z185⟩,⟨Z933,(R (R (R Z4146 u29 29) u78 78) u93 93),Z933,Z933⟩,⟨Z1746,(R Z5125 u78 78),Z1746,Z1746⟩,⟨(R u109 Z2356 109),Z5755,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3385,(R Z7384 u16 16),(R u87 Z332 87)⟩,⟨Z1122,(R (R Z4534 u29 29) u93 93),Z1122,Z1122⟩,⟨Z1913,(R (R Z5247 u29 29) u93 93),Z1913,Z1913⟩,⟨(R u113 Z2553 113),Z6044,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,Z3587,Z471,Z471⟩,⟨Z1242,(R (R Z4827 u29 29) u93 93),Z1242,Z1242⟩,⟨Z2065,Z5397,Z2065,Z2065⟩,⟨Z2763,Z6324,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2952,Z6684,(R u65 Z66 65)⟩,⟨Z751,Z3825,Z751,Z751⟩,⟨(R Z1436 u60 60),(R (R Z5007 u29 29) u93 93),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2249 43),(R (R Z5662 u29 29) u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3229,(R Z7176 u16 16),(R u65 Z221 65)⟩,⟨(R u87 Z981 87),(R (R Z4209 u29 29) u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,(R Z5148 u78 78),Z1781,Z1781⟩,⟨(R Z2456 u64 64),Z5782,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z359,Z3434,(R Z7449 u92 92),Z359⟩,⟨(R u87 Z1175 87),Z4568,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1965,Z5299,Z1965,Z1965⟩,⟨(R u113 Z2604 113),Z6116,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3619,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1302 u93 93),Z4869,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2088,(R (R (R Z5443 u22 22) u29 29) u93 93),Z2088,Z2088⟩,⟨Z2783,Z6388,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z2987 124),Z6782,(R u65 Z118 65)⟩,⟨Z821,Z3874,Z821,Z821⟩,⟨(R (R Z1593 u23 23) u29 29),Z5049,(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 Z2307 45),(R (R Z5713 u29 29) u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z269,(R u128 (R u124 Z3302 124) 128),(R Z7293 u16 16),Z269⟩,⟨Z1002,(R (R (R Z4325 u22 22) u29 29) u93 93),Z1002,Z1002⟩,⟨Z1841,(R Z5168 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2505 49),Z5839,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z386,Z3495,Z7621,Z386⟩,⟨(R u87 Z1191 87),(R (R Z4753 u22 22) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,Z5344,Z1996,Z1996⟩,⟨(R u124 Z2668 124),(R Z6194 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u107 Z545 107),Z3665,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1322,(R Z4912 u78 78),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5469 u22 22),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2817 87),Z6432,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2861 u64 64),(R Z6496 u92 92),(R u65 Z20 65)⟩,⟨Z609,Z3735,Z609,Z609⟩,⟨Z1369,Z4950,Z1369,Z1369⟩,⟨(R u43 Z2217 43),(R (R Z5599 u29 29) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z173,(R u124 Z3080 124),Z6863,Z173⟩,⟨Z907,(R Z4052 u78 78),Z907,Z907⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5090 u22 22) u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z5737 u29 29) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z307,Z3341,(R (R Z7343 u16 16) u92 92),Z307⟩,⟨Z1038,(R (R Z4517 u29 29) u93 93),Z1038,Z1038⟩,⟨Z1880,(R Z5213 u22 22),Z1880,Z1880⟩,⟨(R u49 Z2525 49),Z6005,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3553,Z7797,(R u1 Z423 1)⟩,⟨(R u87 Z1229 87),(R Z4801 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2053,Z5374,Z2053,Z2053⟩,⟨Z2731,(R Z6276 u16 16),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z2883 128),Z6606,(R u1 Z38 1)⟩,⟨Z676,Z3794,Z676,Z676⟩,⟨Z1412,Z4987,Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z5630,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z189,(R u109 Z3145 109),Z7009,Z189⟩,⟨(R Z957 u23 23),(R Z4160 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1754,(R Z5133 u78 78),Z1754,Z1754⟩,⟨(R u109 Z2361 109),Z5761,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3393,(R Z7401 u92 92),(R u87 Z336 87)⟩,⟨Z1128,(R (R Z4538 u29 29) u93 93),Z1128,Z1128⟩,⟨(R u109 Z1930 109),(R (R Z5258 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2557 113),Z6056,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z477,Z3602,Z477,Z477⟩,⟨Z1247,Z4848,Z1247,Z1247⟩,⟨Z2069,Z5406,Z2069,Z2069⟩,⟨Z2770,Z6336,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2970 u60 60),Z6725,(R u65 Z70 65)⟩,⟨Z758,Z3830,Z758,Z758⟩,⟨(R u30 Z1532 30),Z5015,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5691,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3236 u64 64),(R Z7186 u16 16),(R u65 Z231 65)⟩,⟨Z990,Z4214,Z990,Z990⟩,⟨(R u43 Z1793 43),(R Z5153 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5792,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z366,Z3452,Z7475,Z366⟩,⟨(R u87 Z1179 87),Z4636,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1979,Z5308,Z1979,Z1979⟩,⟨(R u113 Z2616 113),(R Z6132 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3635,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1307,Z4878,Z1307,Z1307⟩,⟨Z2093,(R Z5450 u22 22),Z2093,Z2093⟩,⟨Z2787,Z6404,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2991,Z6791,(R u65 Z130 65)⟩,⟨(R Z825 u78 78),Z3881,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1606 87),Z5056,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2311 45),(R (R Z5718 u29 29) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z277,(R u128 (R u124 Z3308 124) 128),(R Z7301 u16 16),Z277⟩,⟨Z1006,(R Z4332 u22 22),Z1006,Z1006⟩,⟨Z1853,(R Z5177 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2509 113),Z5856,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z391,Z3501,(R Z7646 u92 92),Z391⟩,⟨(R u87 Z1195 87),(R Z4761 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2017,Z5350,Z2017,Z2017⟩,⟨(R u124 Z2674 124),Z6216,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u107 Z554 107),Z3674,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1341,(R Z4917 u78 78),Z1341,Z1341⟩,⟨Z2155,(R Z5479 u22 22),Z2155,Z2155⟩,⟨(R u87 Z2829 87),Z6440,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2866 u64 64),(R Z6540 u92 92),(R u65 Z24 65)⟩,⟨(R Z615 u92 92),Z3760,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1383,(R Z4959 u22 22),Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R (R Z5603 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z177,(R u124 Z3092 124),Z6872,Z177⟩,⟨Z922,(R (R Z4080 u29 29) u93 93),Z922,Z922⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5097 u22 22) u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2332 45),(R (R Z5742 u29 29) u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3357,(R (R Z7357 u16 16) u92 92),(R Z321 u23 23)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z4523 u29 29) u93 93),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1886,(R Z5218 u22 22),Z1886,Z1886⟩,⟨(R u49 Z2529 49),Z6012,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3560,Z7820,(R u65 Z440 65)⟩,⟨(R u87 Z1233 87),(R Z4805 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2057,Z5380,Z2057,Z2057⟩,⟨Z2745,(R Z6288 u16 16),Z2745,Z2745⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u49 Z2898 49),Z6620,(R u1 Z42 1)⟩,⟨(R Z693 u16 16),Z3800,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1419,Z4997,Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R Z5653 u29 29) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z193,(R u30 Z3167 30),(R Z7056 u16 16),Z193⟩,⟨(R Z962 u23 23),(R Z4176 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1769,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5769,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z343 87),Z3403,(R Z7424 u92 92),(R u87 Z343 87)⟩,⟨Z1137,(R (R Z4546 u29 29) u93 93),Z1137,Z1137⟩,⟨Z1949,(R (R Z5262 u29 29) u93 93),Z1949,Z1949⟩,⟨(R u49 Z2576 49),Z6076,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z484,Z3608,Z484,Z484⟩,⟨(R Z1276 u29 29),(R (R Z4852 u29 29) u93 93),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2079,Z5417,Z2079,Z2079⟩,⟨Z2775,Z6352,Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z2975 124),Z6752,(R u1 Z89 1)⟩,⟨Z775,Z3845,Z775,Z775⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),Z5027,(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u107 Z2275 107),Z5701,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z244,(R u128 Z3246 128),Z7200,Z244⟩,⟨Z994,Z4246,Z994,Z994⟩,⟨(R u107 Z1815 107),(R Z5159 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),Z5803,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3463,Z7506,(R Z377 u16 16)⟩,⟨(R u87 Z1183 87),Z4694,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1988,(R Z5319 u22 22),Z1988,Z1988⟩,⟨Z2641,Z6156,Z2641,Z2641⟩⟩,⟨⟨(R u43 Z521 43),Z3644,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1312 30),Z4894,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2097,(R (R (R Z5455 u22 22) u29 29) u93 93),Z2097,Z2097⟩,⟨Z2793,(R Z6412 u92 92),Z2793,Z2793⟩⟩⟩,⟨⟨⟨Z149,(R u43 Z3011 43),Z6801,Z149⟩,⟨(R u49 (R u1 Z840 1) 49),Z3885,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1617,Z1617⟩,⟨(R u109 Z2315 109),(R (R Z5723 u29 29) u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z289,Z3318,(R (R Z7310 u16 16) u92 92),Z289⟩,⟨Z1010,(R (R Z4426 u29 29) u93 93),Z1010,Z1010⟩,⟨Z1862,(R Z5185 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2513 113),Z5894,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z396,Z3512,Z7661,Z396⟩,⟨(R u87 Z1199 87),Z4768,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2022,Z5361,Z2022,Z2022⟩,⟨(R u49 Z2688 49),(R Z6236 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z559,Z3683,Z559,Z559⟩,⟨(R (R Z1354 u92 92) u94 94),Z4924,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2178,(R Z5493 u22 22),Z2178,Z2178⟩,⟨Z2834,(R Z6454 u92 92),Z2834,Z2834⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2846,Z6470,(R u1 Z4 1)⟩,⟨(R Z587 u16 16),Z3710,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,Z4939,Z1360,Z1360⟩,⟨Z2204,(R Z5502 u22 22),Z2204,Z2204⟩⟩,⟨⟨Z159,(R u124 (R u107 Z3028 107) 124),Z6833,Z159⟩,⟨(R u113 (R u65 Z872 65) 113),Z3987,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1627 30),(R Z5078 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2321 109),(R (R Z5728 u29 29) u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3323,(R (R Z7333 u16 16) u92 92),(R Z297 u78 78)⟩,⟨Z1022,(R (R Z4470 u29 29) u93 93),Z1022,Z1022⟩,⟨Z1870,Z5196,Z1870,Z1870⟩,⟨(R u113 Z2518 113),Z5972,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z401,Z3522,(R Z7695 u92 92),Z401⟩,⟨Z1221,Z4791,Z1221,Z1221⟩,⟨Z2046,(R (R Z5366 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u113 Z2712 113),(R Z6248 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2873,(R Z6552 u92 92),(R u65 Z30 65)⟩,⟨(R u45 Z625 45),Z3765,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1403,(R Z4965 u22 22),Z1403,Z1403⟩,⟨(R u107 Z2227 107),Z5609,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z182,(R u45 Z3111 45),(R (R Z6922 u16 16) u92 92),Z182⟩,⟨Z930,(R Z4143 u78 78),Z930,Z930⟩,⟨Z1742,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1742,Z1742⟩,⟨(R u45 Z2337 45),(R (R Z5749 u29 29) u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3378,(R Z7375 u16 16),(R u87 Z329 87)⟩,⟨(R u87 Z1071 87),(R (R Z4531 u29 29) u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),Z5237,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2550 113),Z6032,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z463,Z3582,Z463,Z463⟩,⟨Z1239,(R Z4811 u22 22),Z1239,Z1239⟩,⟨Z2062,Z5392,Z2062,Z2062⟩,⟨(R Z2757 u22 22),Z6304,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2937 113),Z6664,(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z3817,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1430,(R (R Z5004 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R (R Z5658 u29 29) u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z205 1),(R Z3209 u94 94),Z7159,(R u1 Z205 1)⟩,⟨Z971,(R Z4196 u22 22),Z971,Z971⟩,⟨Z1775,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5777,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z353,Z3417,(R Z7445 u92 92),Z353⟩,⟨(R Z1145 u94 94),(R (R Z4551 u29 29) u93 93),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1960,Z5283,Z1960,Z1960⟩,⟨(R u49 Z2591 49),Z6096,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z3616,Z500,Z500⟩,⟨Z1290,(R (R Z4858 u29 29) u93 93),Z1290,Z1290⟩,⟨Z2085,(R Z5437 u22 22),Z2085,Z2085⟩,⟨Z2780,Z6378,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z2984 124),(R Z6774 u16 16),(R u65 Z115 65)⟩,⟨Z811,Z3866,Z811,Z811⟩,⟨Z1579,Z5045,Z1579,Z1579⟩,⟨(R u45 Z2300 45),(R (R Z5710 u29 29) u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z262,(R u128 (R u124 Z3296 124) 128),(R Z7251 u92 92),Z262⟩,⟨Z999,(R (R Z4272 u29 29) u93 93),Z999,Z999⟩,⟨Z1833,(R Z5165 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2496 49),Z5828,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z383,Z3489,Z7554,Z383⟩,⟨(R u87 Z1188 87),(R Z4736 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1993,(R (R Z5341 u29 29) u93 93),Z1993,Z1993⟩,⟨(R u124 Z2662 124),Z6182,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u43 Z531 43),Z3658,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1319 30),(R Z4909 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2812 u23 23),Z6426,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2853,Z6480,(R u1 Z12 1)⟩,⟨Z593,Z3719,Z593,Z593⟩,⟨Z1366,Z4944,Z1366,Z1366⟩,⟨(R u43 Z2213 43),Z5592,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z164,(R u107 Z3041 107),Z6856,Z164⟩,⟨(R Z904 u22 22),(R (R Z4007 u29 29) u93 93),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u128 Z1660 128),(R Z5086 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2325 109),(R (R Z5733 u29 29) u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z302,Z3328,(R Z7338 u16 16),Z302⟩,⟨Z1031,(R (R Z4514 u29 29) u93 93),Z1031,Z1031⟩,⟨Z1877,Z5206,Z1877,Z1877⟩,⟨Z2522,Z5988,Z2522,Z2522⟩⟩,⟨⟨Z405,Z3546,(R Z7754 u92 92),Z405⟩,⟨(R (R Z1225 u22 22) u23 23),Z4795,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2050,(R (R Z5371 u29 29) u93 93),Z2050,Z2050⟩,⟨(R u113 Z2719 113),(R Z6268 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨Z35,Z2879,(R Z6562 u92 92),Z35⟩,⟨(R u109 Z657 109),Z3773,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1409 u92 92),Z4983,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2232 107),Z5616,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,(R u109 Z3137 109),(R Z6994 u92 92),Z186⟩,⟨Z934,(R (R (R Z4147 u29 29) u78 78) u93 93),Z934,Z934⟩,⟨Z1748,(R Z5126 u78 78),Z1748,Z1748⟩,⟨(R u109 Z2357 109),Z5756,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z333,Z3388,(R Z7385 u16 16),Z333⟩,⟨Z1124,(R (R Z4535 u29 29) u93 93),Z1124,Z1124⟩,⟨(R u109 Z1918 109),Z5248,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2554 113),Z6048,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z472,Z3598,Z472,Z472⟩,⟨Z1243,Z4834,Z1243,Z1243⟩,⟨Z2066,Z5398,Z2066,Z2066⟩,⟨Z2764,Z6326,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2963,Z6692,(R u65 Z67 65)⟩,⟨Z752,Z3826,Z752,Z752⟩,⟨(R Z1437 u60 60),(R (R Z5008 u29 29) u93 93),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2251 43),Z5666,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3232 u64 64),(R Z7177 u16 16),(R u65 Z225 65)⟩,⟨Z982,(R (R Z4210 u29 29) u93 93),Z982,Z982⟩,⟨Z1782,(R Z5150 u78 78),Z1782,Z1782⟩,⟨(R Z2457 u16 16),Z5788,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z360,Z3436,(R Z7451 u92 92),Z360⟩,⟨(R u87 Z1176 87),Z4572,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1966,Z5301,Z1966,Z1966⟩,⟨(R u113 Z2605 113),Z6118,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3620,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1304,Z4871,Z1304,Z1304⟩,⟨Z2090,(R Z5445 u22 22),Z2090,Z2090⟩,⟨Z2784,Z6392,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z2988 124),(R Z6783 u92 92),(R u65 Z126 65)⟩,⟨Z822,Z3875,Z822,Z822⟩,⟨(R (R Z1594 u23 23) u29 29),Z5050,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 Z2308 45),(R (R Z5715 u29 29) u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z270 u22 22),(R u128 (R u124 Z3303 124) 128),(R Z7295 u16 16),(R Z270 u22 22)⟩,⟨Z1003,(R (R (R Z4326 u22 22) u29 29) u93 93),Z1003,Z1003⟩,⟨Z1849,(R Z5171 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2506 113),Z5841,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z387,Z3496,(R Z7633 u92 92),Z387⟩,⟨(R u87 Z1192 87),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,Z5346,Z2006,Z2006⟩,⟨(R u124 Z2669 124),(R Z6196 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u107 Z547 107),Z3670,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1324 30),(R Z4913 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5473 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2820 87),Z6434,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2862 u64 64),Z6504,(R u65 Z21 65)⟩,⟨(R Z612 u92 92),Z3756,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1371,Z4951,Z1371,Z1371⟩,⟨(R u43 Z2218 43),(R (R Z5600 u29 29) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z174,(R u128 (R u124 Z3083 124) 128),Z6869,Z174⟩,⟨(R Z908 u22 22),(R (R Z4077 u29 29) u93 93),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1678,(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93),Z1678,Z1678⟩,⟨Z2329,(R (R Z5738 u29 29) u93 93),Z2329,Z2329⟩⟩,⟨⟨Z309,Z3351,(R Z7351 u16 16),Z309⟩,⟨(R Z1040 u92 92),(R (R Z4519 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1882,(R Z5215 u22 22),Z1882,Z1882⟩,⟨(R u49 Z2526 49),Z6006,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,Z3555,Z7798,Z429⟩,⟨(R u87 Z1230 87),(R (R (R Z4802 u22 22) u29 29) u93 93),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2054,Z5375,Z2054,Z2054⟩,⟨Z2734,(R Z6278 u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z2884 128),Z6608,(R u1 Z39 1)⟩,⟨(R u30 Z677 30),Z3795,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1414,Z4990,Z1414,Z1414⟩,⟨(R u107 Z2236 107),Z5638,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z190,(R Z3153 u93 93),Z7010,Z190⟩,⟨(R Z958 u23 23),(R Z4166 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1755,(R Z5136 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2363 109),Z5763,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3394,Z7405,(R u87 Z340 87)⟩,⟨Z1131,(R (R Z4539 u29 29) u93 93),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R (R Z5259 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2558 113),(R Z6064 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3603,Z478,Z478⟩,⟨Z1253,(R (R Z4849 u29 29) u93 93),Z1253,Z1253⟩,⟨Z2076,Z5408,Z2076,Z2076⟩,⟨Z2772,Z6340,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2971,(R Z6732 u16 16),(R u65 Z71 65)⟩,⟨Z772,Z3831,Z772,Z772⟩,⟨(R u30 Z1535 30),Z5016,(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u107 Z2272 107),Z5696,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3237,Z7191,(R u65 Z232 65)⟩,⟨Z991,Z4216,Z991,Z991⟩,⟨(R u43 Z1801 43),(R Z5155 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u128 Z2475 128),Z5794,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z369,Z3454,Z7476,Z369⟩,⟨(R u87 Z1180 87),Z4648,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1981,Z5312,Z1981,Z1981⟩,⟨(R u113 Z2617 113),Z6140,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z3637,Z512,Z512⟩,⟨(R u30 Z1308 30),Z4879,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2094,(R Z5452 u22 22),Z2094,Z2094⟩,⟨Z2789,Z6406,Z2789,Z2789⟩⟩⟩,⟨⟨⟨Z139,Z2992,Z6794,Z139⟩,⟨(R Z826 u78 78),Z3882,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1607 87),(R Z5057 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2312 45),(R (R Z5719 u29 29) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z283,(R u128 (R u124 Z3309 124) 128),(R Z7302 u16 16),Z283⟩,⟨Z1007,(R Z4365 u22 22),Z1007,Z1007⟩,⟨Z1856,(R Z5181 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2510 113),Z5858,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z392,Z3503,(R Z7647 u92 92),Z392⟩,⟨(R u87 Z1196 87),(R Z4763 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2018,(R (R Z5352 u29 29) u93 93),Z2018,Z2018⟩,⟨Z2677,Z6220,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z556 107),Z3675,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1342,(R Z4919 u78 78),Z1342,Z1342⟩,⟨Z2175,(R Z5480 u22 22),Z2175,Z2175⟩,⟨(R u87 Z2831 87),Z6442,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2867,(R Z6542 u92 92),(R u65 Z25 65)⟩,⟨(R Z616 u92 92),Z3761,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1385,(R Z4960 u22 22),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R (R Z5604 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z178,(R u128 (R u124 Z3095 124) 128),(R Z6885 u16 16),Z178⟩,⟨Z923,Z4084,Z923,Z923⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5098 u22 22) u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2333 45),(R (R Z5743 u29 29) u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3372,(R (R Z7360 u16 16) u92 92),(R Z323 u23 23)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z4524 u29 29) u93 93),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1887,(R Z5220 u22 22),Z1887,Z1887⟩,⟨(R u49 Z2530 49),Z6013,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3572,Z7835,(R u65 Z446 65)⟩,⟨(R u87 Z1234 87),(R Z4806 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2058,Z5382,Z2058,Z2058⟩,⟨Z2746,Z6296,Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2902 49),Z6624,(R u1 Z43 1)⟩,⟨Z724,Z3810,Z724,Z724⟩,⟨Z1421,Z5000,Z1421,Z1421⟩,⟨(R u107 Z2240 107),(R (R Z5654 u29 29) u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z194,(R u30 Z3176 30),(R Z7062 u16 16),Z194⟩,⟨(R u87 Z967 87),(R Z4184 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1770,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5770,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z344,Z3405,Z7428,Z344⟩,⟨Z1140,(R (R Z4547 u29 29) u93 93),Z1140,Z1140⟩,⟨Z1950,(R (R Z5263 u29 29) u93 93),Z1950,Z1950⟩,⟨(R u49 Z2579 49),Z6080,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z3611,Z488,Z488⟩,⟨Z1278,(R (R Z4853 u29 29) u93 93),Z1278,Z1278⟩,⟨Z2080,(R (R (R Z5432 u22 22) u29 29) u93 93),Z2080,Z2080⟩,⟨Z2776,Z6356,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z2976 124),Z6758,(R u1 Z91 1)⟩,⟨Z776,Z3847,Z776,Z776⟩,⟨(R u30 (R (R Z1544 u22 22) u29 29) 30),Z5034,(R u30 (R (R Z1544 u22 22) u29 29) 30),(R u30 (R (R Z1544 u22 22) u29 29) 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5703,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z247,Z3263,(R Z7228 u92 92),Z247⟩,⟨Z995,Z4247,Z995,Z995⟩,⟨(R u107 Z1818 107),(R Z5160 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),Z5807,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3464,Z7507,(R Z378 u16 16)⟩,⟨(R u87 Z1184 87),Z4696,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1989,(R Z5321 u22 22),Z1989,Z1989⟩,⟨Z2647,Z6160,Z2647,Z2647⟩⟩,⟨⟨(R u43 Z522 43),Z3652,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1313 30),Z4903,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2098,(R (R (R Z5456 u22 22) u29 29) u93 93),Z2098,Z2098⟩,⟨Z2795,Z6418,Z2795,Z2795⟩⟩⟩,⟨⟨⟨Z150,(R u43 Z3015 43),Z6812,Z150⟩,⟨(R u49 (R u1 Z846 1) 49),Z3886,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1618 87),(R Z5071 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),(R (R Z5724 u29 29) u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z292,Z3319,(R Z7314 u16 16),Z292⟩,⟨Z1014,(R (R Z4427 u29 29) u93 93),Z1014,Z1014⟩,⟨Z1863,(R Z5186 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2514 113),Z5956,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z397,Z3514,Z7667,Z397⟩,⟨Z1201,(R Z4769 u22 22),Z1201,Z1201⟩,⟨Z2023,Z5362,Z2023,Z2023⟩,⟨(R u49 Z2692 49),(R Z6240 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z565,Z3684,Z565,Z565⟩,⟨(R (R Z1355 u92 92) u94 94),Z4925,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2199,(R Z5494 u22 22),Z2199,Z2199⟩,⟨Z2840,(R Z6456 u92 92),Z2840,Z2840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2847,Z6472,(R u1 Z5 1)⟩,⟨(R Z588 u16 16),Z3712,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1361,Z4940,Z1361,Z1361⟩,⟨Z2205,(R Z5504 u22 22),Z2205,Z2205⟩⟩,⟨⟨Z160,(R u124 (R u107 Z3031 107) 124),Z6837,Z160⟩,⟨(R u113 (R u65 Z875 65) 113),Z3997,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R Z5079 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2322 109),(R (R Z5730 u29 29) u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3324,(R Z7335 u16 16),(R Z298 u78 78)⟩,⟨Z1025,(R (R Z4471 u29 29) u93 93),Z1025,Z1025⟩,⟨Z1873,(R (R Z5197 u29 29) u93 93),Z1873,Z1873⟩,⟨(R u113 Z2519 113),Z5978,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z402,Z3524,(R Z7746 u92 92),Z402⟩,⟨(R (R Z1222 u22 22) u23 23),Z4792,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2047,(R (R Z5367 u29 29) u93 93),Z2047,Z2047⟩,⟨(R u113 Z2713 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z2874 128),(R Z6553 u92 92),(R u65 Z31 65)⟩,⟨(R u45 Z627 45),Z3767,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1404,Z4979,Z1404,Z1404⟩,⟨(R u107 Z2228 107),Z5610,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z183,(R u45 Z3117 45),(R Z6925 u16 16),Z183⟩,⟨Z931,(R Z4144 u78 78),Z931,Z931⟩,⟨Z1743,(R Z5117 u78 78),Z1743,Z1743⟩,⟨(R u45 Z2338 45),(R (R Z5752 u29 29) u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z330,Z3382,(R Z7377 u16 16),Z330⟩,⟨(R u87 Z1072 87),(R (R Z4532 u29 29) u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1904 45),Z5241,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2551 113),Z6036,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,Z3583,Z466,Z466⟩,⟨Z1240,(R Z4812 u22 22),Z1240,Z1240⟩,⟨Z2063,Z5393,Z2063,Z2063⟩,⟨(R Z2759 u22 22),(R Z6312 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2942,Z6676,(R u65 Z64 65)⟩,⟨(R Z749 u16 16),Z3818,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1434,(R (R Z5005 u29 29) u93 93),Z1434,Z1434⟩,⟨(R u43 Z2246 43),(R (R Z5659 u29 29) u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3211,Z7160,(R u1 Z206 1)⟩,⟨(R u87 Z979 87),Z4201,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5778,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z354,Z3432,(R Z7447 u92 92),Z354⟩,⟨(R Z1146 u94 94),(R (R Z4552 u29 29) u93 93),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1962,Z5290,Z1962,Z1962⟩,⟨(R u113 Z2602 113),(R Z6108 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z3617,Z501,Z501⟩,⟨Z1296,Z4866,Z1296,Z1296⟩,⟨Z2086,(R Z5439 u22 22),Z2086,Z2086⟩,⟨Z2781,Z6380,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z2985 124),Z6779,(R u65 Z116 65)⟩,⟨Z812,Z3868,Z812,Z812⟩,⟨Z1582,Z5046,Z1582,Z1582⟩,⟨(R u45 Z2301 45),(R (R Z5711 u29 29) u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z265,(R u128 (R u124 Z3297 124) 128),(R Z7255 u92 92),Z265⟩,⟨Z1000,Z4276,Z1000,Z1000⟩,⟨Z1837,(R Z5166 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2497 49),Z5830,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z384,Z3491,(R Z7568 u92 92),Z384⟩,⟨(R u87 Z1189 87),(R (R Z4740 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1994,Z5342,Z1994,Z1994⟩,⟨(R u124 Z2663 124),Z6184,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u43 Z532 43),Z3660,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u30 Z1320 30),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2813 u23 23),Z6428,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2856,Z6484,(R u1 Z18 1)⟩,⟨Z596,Z3722,Z596,Z596⟩,⟨Z1367,Z4946,Z1367,Z1367⟩,⟨(R u43 Z2214 43),Z5597,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z165,(R u107 Z3044 107),Z6857,Z165⟩,⟨(R Z905 u22 22),(R (R Z4008 u29 29) u93 93),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u128 Z1661 128),(R Z5087 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2326 109),(R (R Z5734 u29 29) u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z304,Z3333,(R Z7339 u16 16),Z304⟩,⟨(R Z1036 u92 92),(R (R Z4515 u29 29) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1878,(R Z5210 u22 22),Z1878,Z1878⟩,⟨(R u49 Z2523 49),(R Z5992 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z406,Z3547,(R Z7755 u92 92),Z406⟩,⟨(R Z1227 u22 22),Z4797,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2051,(R (R Z5372 u29 29) u93 93),Z2051,Z2051⟩,⟨(R u113 Z2720 113),(R Z6270 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z2880 128),(R Z6564 u92 92),(R u1 Z36 1)⟩,⟨(R u109 Z659 109),Z3774,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1410 u92 92),Z4984,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2233 107),Z5621,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,(R u109 Z3139 109),(R Z6995 u92 92),Z187⟩,⟨Z936,(R (R (R Z4148 u29 29) u78 78) u93 93),Z936,Z936⟩,⟨Z1749,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1749,Z1749⟩,⟨(R u109 Z2358 109),Z5757,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u87 Z334 87),Z3390,(R Z7388 u16 16),(R u87 Z334 87)⟩,⟨Z1125,(R (R Z4536 u29 29) u93 93),Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z5252,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2555 113),Z6050,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z474,Z3599,Z474,Z474⟩,⟨Z1244,(R (R Z4838 u29 29) u93 93),Z1244,Z1244⟩,⟨Z2067,Z5399,Z2067,Z2067⟩,⟨Z2768,Z6328,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2965,Z6696,(R u65 Z68 65)⟩,⟨Z753,Z3828,Z753,Z753⟩,⟨(R Z1439 u60 60),(R (R Z5010 u29 29) u93 93),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2269 107),Z5670,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3234 u64 64),(R (R Z7178 u16 16) u92 92),(R u65 Z226 65)⟩,⟨Z986,(R (R Z4211 u29 29) u93 93),Z986,Z986⟩,⟨Z1784,(R Z5151 u78 78),Z1784,Z1784⟩,⟨(R (R Z2458 u16 16) u64 64),Z5789,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z363,Z3439,Z7466,Z363⟩,⟨(R u87 Z1177 87),Z4576,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1967,Z5302,Z1967,Z1967⟩,⟨(R u113 Z2613 113),Z6120,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3632,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1305 u93 93),Z4872,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2091,(R Z5446 u22 22),Z2091,Z2091⟩,⟨Z2785,Z6396,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2989,Z6787,(R u65 Z127 65)⟩,⟨Z823,Z3878,Z823,Z823⟩,⟨(R u87 Z1603 87),Z5052,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2309 45),(R (R Z5716 u29 29) u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z272 u22 22),(R u128 Z3305 128),(R Z7296 u16 16),(R Z272 u22 22)⟩,⟨Z1004,(R (R (R Z4327 u22 22) u29 29) u93 93),Z1004,Z1004⟩,⟨Z1850,(R Z5172 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z5843,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z388,Z3498,Z7637,Z388⟩,⟨(R u87 Z1193 87),(R Z4759 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2008,Z5347,Z2008,Z2008⟩,⟨(R u124 Z2671 124),Z6204,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u107 Z548 107),Z3671,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1325 30),(R Z4914 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5474 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2823 87),Z6436,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2864 u64 64),Z6508,(R u65 Z22 65)⟩,⟨Z613,Z3758,Z613,Z613⟩,⟨Z1381,(R Z4953 u22 22),Z1381,Z1381⟩,⟨(R u43 Z2219 43),(R (R Z5601 u29 29) u93 93),(R u43 Z2219 43),(R u43 Z2219 43)⟩⟩,⟨⟨Z175,(R u128 (R u124 Z3089 124) 128),Z6870,Z175⟩,⟨Z920,(R (R Z4078 u29 29) u93 93),Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5094 u22 22) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2330 45),(R (R Z5739 u29 29) u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z315,Z3352,(R (R Z7354 u16 16) u92 92),Z315⟩,⟨(R Z1041 u92 92),(R (R Z4520 u29 29) u93 93),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1884,(R Z5216 u22 22),Z1884,Z1884⟩,⟨(R u49 Z2527 49),Z6007,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3557,Z7803,(R u65 Z434 65)⟩,⟨(R u87 Z1231 87),(R Z4803 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2055,Z5377,Z2055,Z2055⟩,⟨Z2737,(R Z6280 u16 16),Z2737,Z2737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z2886 128),Z6612,(R u1 Z40 1)⟩,⟨(R u30 Z679 30),Z3797,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1416,(R (R Z4991 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u107 Z2237 107),Z5639,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z191,Z3158,Z7016,Z191⟩,⟨(R Z959 u23 23),(R Z4168 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1756,(R Z5137 u78 78),Z1756,Z1756⟩,⟨(R Z2381 u78 78),Z5766,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z341,Z3395,Z7406,Z341⟩,⟨Z1133,(R (R Z4540 u29 29) u93 93),Z1133,Z1133⟩,⟨Z1939,(R (R Z5260 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2574,Z6070,Z2574,Z2574⟩⟩,⟨⟨Z480,Z3604,Z480,Z480⟩,⟨Z1254,(R (R Z4850 u29 29) u93 93),Z1254,Z1254⟩,⟨Z2077,Z5410,Z2077,Z2077⟩,⟨Z2773,Z6344,Z2773,Z2773⟩⟩⟩,⟨⟨⟨Z87,(R Z2972 u60 60),Z6742,Z87⟩,⟨Z773,Z3842,Z773,Z773⟩,⟨(R u30 Z1538 30),Z5019,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u107 Z2273 107),Z5697,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z237 65),(R u128 Z3239 128),(R Z7192 u92 92),(R u65 Z237 65)⟩,⟨Z992,Z4240,Z992,Z992⟩,⟨(R u43 Z1802 43),(R Z5156 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u128 Z2481 128),Z5797,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z372,Z3460,Z7483,Z372⟩,⟨(R u87 Z1181 87),Z4676,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,(R (R (R Z5316 u22 22) u29 29) u93 93),Z1982,Z1982⟩,⟨Z2628,Z6148,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z516 43),Z3639,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1309,Z4884,Z1309,Z1309⟩,⟨Z2095,(R Z5453 u22 22),Z2095,Z2095⟩,⟨Z2790,Z6408,Z2790,Z2790⟩⟩⟩,⟨⟨⟨Z141,Z2997,(R Z6796 u92 92),Z141⟩,⟨(R Z827 u78 78),Z3883,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u87 Z1615 87),(R (R Z5058 u22 22) u78 78),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2313 109),(R (R Z5720 u29 29) u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z285,(R u128 Z3314 128),(R Z7305 u16 16),Z285⟩,⟨Z1008,(R Z4367 u22 22),Z1008,Z1008⟩,⟨Z1858,(R Z5182 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z5859,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z393,Z3505,(R Z7649 u92 92),Z393⟩,⟨(R u87 Z1197 87),(R Z4764 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2020,Z5353,Z2020,Z2020⟩,⟨Z2681,Z6224,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3680,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1343,(R Z4920 u78 78),Z1343,Z1343⟩,⟨Z2176,(R Z5489 u22 22),Z2176,Z2176⟩,⟨(R u87 Z2832 87),Z6444,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z2868 128),(R Z6544 u92 92),(R u65 Z27 65)⟩,⟨(R Z617 u92 92),Z3762,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1397,(R Z4961 u22 22),Z1397,Z1397⟩,⟨(R u43 Z2224 43),(R (R Z5606 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z179,(R u124 (R Z3102 u92 92) 124),Z6898,Z179⟩,⟨Z924,Z4088,Z924,Z924⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5100 u22 22) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2334 45),(R (R Z5745 u29 29) u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z324 u23 23),Z3373,(R Z7371 u16 16),(R Z324 u23 23)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4528 u29 29) u93 93),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1888,(R Z5221 u22 22),Z1888,Z1888⟩,⟨(R u49 Z2531 49),Z6016,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3575,Z455,Z455⟩,⟨(R u87 Z1235 87),(R Z4807 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2059,Z5383,Z2059,Z2059⟩,⟨Z2748,Z6298,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2921 113),Z6640,(R u1 Z44 1)⟩,⟨Z741,Z3811,Z741,Z741⟩,⟨Z1424,Z5001,Z1424,Z1424⟩,⟨(R u107 Z2241 107),(R (R Z5655 u29 29) u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z195 1),(R u30 Z3177 30),(R Z7108 u92 92),(R u1 Z195 1)⟩,⟨(R u87 Z968 87),(R Z4188 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1771,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5772,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z345 87),Z3412,Z7429,(R u87 Z345 87)⟩,⟨(R Z1142 u94 94),(R (R Z4548 u29 29) u93 93),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1955,(R (R Z5264 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z3613,Z489,Z489⟩,⟨(R Z1279 u29 29),(R (R Z4854 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2081,(R Z5433 u22 22),Z2081,Z2081⟩,⟨Z2777,(R Z6364 u92 92),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2979,(R Z6767 u16 16),(R u1 Z99 1)⟩,⟨Z808,Z3849,Z808,Z808⟩,⟨(R u30 (R Z1545 u22 22) 30),Z5036,(R u30 (R Z1545 u22 22) 30),(R u30 (R Z1545 u22 22) 30)⟩,⟨(R u107 Z2277 107),Z5707,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z249,(R u128 (R u124 Z3291 124) 128),Z7232,Z249⟩,⟨Z996,Z4252,Z996,Z996⟩,⟨(R u107 Z1819 107),(R Z5161 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2492 49),Z5816,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3465,(R Z7525 u92 92),(R Z379 u16 16)⟩,⟨(R u87 Z1185 87),Z4704,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1990,(R Z5323 u22 22),Z1990,Z1990⟩,⟨(R Z2650 u60 60),(R Z6172 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z525 43),Z3653,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1314 30),(R Z4905 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2099,(R (R (R Z5457 u22 22) u29 29) u93 93),Z2099,Z2099⟩,⟨Z2801,Z6420,Z2801,Z2801⟩⟩⟩,⟨⟨⟨Z152,(R u43 Z3016 43),(R Z6819 u92 92),Z152⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z3930 u29 29) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u93 93),(R Z5075 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2317 109),(R (R Z5725 u29 29) u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3320,(R Z7315 u16 16),(R Z294 u78 78)⟩,⟨Z1016,(R (R Z4428 u29 29) u93 93),Z1016,Z1016⟩,⟨Z1866,(R Z5188 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2515 113),Z5960,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z398,Z3517,Z7673,Z398⟩,⟨Z1218,(R (R Z4773 u29 29) u93 93),Z1218,Z1218⟩,⟨Z2032,(R (R Z5363 u29 29) u93 93),Z2032,Z2032⟩,⟨(R u49 Z2693 49),(R Z6242 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z579,Z3688,Z579,Z579⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z4926 u29 29) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2201,(R Z5497 u22 22),Z2201,Z2201⟩,⟨Z2841,Z6464,Z2841,Z2841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2850,Z6474,(R u1 Z8 1)⟩,⟨(R Z590 u16 16),Z3713,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1362,(R (R Z4941 u29 29) u93 93),Z1362,Z1362⟩,⟨Z2206,(R (R Z5587 u29 29) u93 93),Z2206,Z2206⟩⟩,⟨⟨Z161,(R u124 (R u107 Z3033 107) 124),(R Z6842 u92 92),Z161⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4005 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1636 30),(R Z5081 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2323 109),(R (R Z5731 u29 29) u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3325,(R Z7336 u16 16),(R Z299 u78 78)⟩,⟨Z1027,(R (R Z4472 u29 29) u93 93),Z1027,Z1027⟩,⟨Z1875,Z5201,Z1875,Z1875⟩,⟨(R u113 Z2520 113),Z5980,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z403,Z3525,(R Z7748 u92 92),Z403⟩,⟨(R (R Z1223 u22 22) u23 23),Z4793,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2048,(R (R Z5368 u29 29) u93 93),Z2048,Z2048⟩,⟨(R u113 Z2714 113),(R Z6261 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z2877 128),(R Z6556 u92 92),(R u65 Z32 65)⟩,⟨(R u45 Z631 45),Z3769,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1407 u92 92),(R (R Z4980 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2229 107),Z5611,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,(R u45 Z3119 45),(R Z6926 u16 16),Z184⟩,⟨Z932,(R (R (R Z4145 u29 29) u78 78) u93 93),Z932,Z932⟩,⟨Z1745,(R Z5120 u78 78),Z1745,Z1745⟩,⟨(R u45 Z2339 45),Z5754,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z331,Z3384,(R Z7383 u16 16),Z331⟩,⟨(R Z1093 u93 93),(R (R Z4533 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1905 45),Z5245,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2552 113),(R Z6040 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z470,Z3585,Z470,Z470⟩,⟨Z1241,Z4826,Z1241,Z1241⟩,⟨Z2064,Z5395,Z2064,Z2064⟩,⟨(R Z2760 u22 22),Z6320,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2946,Z6680,(R u65 Z65 65)⟩,⟨Z750,Z3823,Z750,Z750⟩,⟨(R Z1435 u60 60),(R (R Z5006 u29 29) u93 93),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2247 43),(R (R Z5661 u29 29) u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z207 1),Z3226,(R Z7173 u16 16),(R u1 Z207 1)⟩,⟨(R u87 Z980 87),Z4203,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1780,Z1780⟩,⟨Z2435,Z5779,Z2435,Z2435⟩⟩,⟨⟨Z356,Z3433,(R Z7448 u92 92),Z356⟩,⟨(R Z1147 u94 94),Z4556,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1964,Z5296,Z1964,Z1964⟩,⟨(R u113 Z2603 113),Z6112,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z3618,Z505,Z505⟩,⟨(R Z1301 u93 93),Z4868,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2087,(R Z5441 u22 22),Z2087,Z2087⟩,⟨Z2782,Z6384,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z2986 124),Z6781,(R u65 Z117 65)⟩,⟨Z820,Z3873,Z820,Z820⟩,⟨Z1591,Z5047,Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R (R Z5712 u29 29) u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z268 u22 22),(R u128 (R u124 Z3301 124) 128),Z7280,(R Z268 u22 22)⟩,⟨Z1001,(R Z4318 u22 22),Z1001,Z1001⟩,⟨Z1840,(R Z5167 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2499 49),Z5837,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z385,Z3493,Z7616,Z385⟩,⟨(R u87 Z1190 87),(R Z4752 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1995,Z5343,Z1995,Z1995⟩,⟨(R u124 Z2665 124),Z6188,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3661,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1321,(R Z4911 u78 78),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2816,Z6430,Z2816,Z2816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2859,Z6488,(R u65 Z19 65)⟩,⟨Z602,Z3733,Z602,Z602⟩,⟨Z1368,Z4947,Z1368,Z1368⟩,⟨(R u43 Z2216 43),(R (R Z5598 u29 29) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z172,(R u107 Z3045 107),Z6858,Z172⟩,⟨(R Z906 u22 22),Z4042,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1671 128),(R (R Z5089 u22 22) u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2327 109),(R (R Z5736 u29 29) u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z305,Z3339,(R Z7341 u16 16),Z305⟩,⟨(R Z1037 u92 92),(R (R Z4516 u29 29) u93 93),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1879,(R (R (R Z5211 u22 22) u29 29) u93 93),Z1879,Z1879⟩,⟨(R u49 Z2524 49),Z6000,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3550,(R Z7756 u92 92),(R u1 Z414 1)⟩,⟨(R u87 Z1228 87),(R Z4800 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2052,Z5373,Z2052,Z2052⟩,⟨(R u113 Z2726 113),(R Z6272 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z2881 128),Z6604,(R u1 Z37 1)⟩,⟨(R (R Z665 u78 78) u93 93),Z3793,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1411 u92 92),Z4985,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2234 107),Z5623,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,(R u109 Z3143 109),(R Z6997 u92 92),Z188⟩,⟨Z956,(R Z4156 u78 78),Z956,Z956⟩,⟨Z1752,(R Z5129 u78 78),Z1752,Z1752⟩,⟨(R u109 Z2360 109),Z5760,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z335,Z3392,Z7399,Z335⟩,⟨Z1127,(R (R Z4537 u29 29) u93 93),Z1127,Z1127⟩,⟨(R u109 Z1925 109),Z5256,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2556 113),Z6052,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3601,Z475,Z475⟩,⟨Z1246,Z4844,Z1246,Z1246⟩,⟨Z2068,Z5401,Z2068,Z2068⟩,⟨Z2769,Z6332,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2968 u60 60),(R Z6715 u16 16),(R u65 Z69 65)⟩,⟨Z755,Z3829,Z755,Z755⟩,⟨(R u30 Z1531 30),(R (R Z5011 u29 29) u93 93),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2270 107),Z5685,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3235 u64 64),(R Z7182 u16 16),(R u65 Z227 65)⟩,⟨Z989,(R (R Z4212 u29 29) u93 93),Z989,Z989⟩,⟨(R u43 Z1789 43),(R Z5152 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5791,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z365,Z3451,Z7474,Z365⟩,⟨(R u87 Z1178 87),Z4588,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1969,Z5305,Z1969,Z1969⟩,⟨(R u113 Z2614 113),Z6124,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3633,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1306 u93 93),Z4876,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2092,(R Z5449 u22 22),Z2092,Z2092⟩,⟨Z2786,Z6402,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2990,Z6788,(R u65 Z128 65)⟩,⟨(R Z824 u78 78),Z3880,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1604,Z5053,Z1604,Z1604⟩,⟨(R u45 Z2310 45),(R (R Z5717 u29 29) u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z276,(R u128 (R u124 Z3307 124) 128),(R (R Z7297 u16 16) u92 92),Z276⟩,⟨Z1005,(R (R (R Z4328 u22 22) u29 29) u93 93),Z1005,Z1005⟩,⟨Z1851,(R Z5173 u78 78),Z1851,Z1851⟩,⟨(R u113 Z2508 113),Z5853,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z390,Z3500,(R Z7644 u92 92),Z390⟩,⟨(R u87 Z1194 87),(R Z4760 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2012,Z5348,Z2012,Z2012⟩,⟨(R u124 Z2672 124),Z6208,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3672,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1326 30),(R Z4915 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5476 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2828 87),Z6438,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2865 u64 64),Z6516,(R u65 Z23 65)⟩,⟨(R Z614 u92 92),Z3759,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1382,(R (R (R Z4955 u22 22) u29 29) u93 93),Z1382,Z1382⟩,⟨(R u43 Z2221 43),(R (R Z5602 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z176,(R u128 (R u124 Z3090 124) 128),Z6871,Z176⟩,⟨Z921,(R (R Z4079 u29 29) u93 93),Z921,Z921⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5095 u22 22) u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2331 45),(R (R Z5741 u29 29) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z318,Z3353,(R (R Z7356 u16 16) u92 92),Z318⟩,⟨Z1042,(R (R Z4521 u29 29) u93 93),Z1042,Z1042⟩,⟨Z1885,(R Z5217 u22 22),Z1885,Z1885⟩,⟨(R u49 Z2528 49),Z6008,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3559,Z7819,(R u65 Z437 65)⟩,⟨(R u87 Z1232 87),(R Z4804 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2056,Z5378,Z2056,Z2056⟩,⟨Z2742,(R Z6284 u16 16),Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2889,Z6616,(R u1 Z41 1)⟩,⟨(R u30 Z688 30),Z3799,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1418,Z4996,Z1418,Z1418⟩,⟨(R u107 Z2238 107),Z5646,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z192,(R u30 Z3165 30),Z7024,Z192⟩,⟨Z960,(R Z4172 u78 78),Z960,Z960⟩,⟨Z1768,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5767,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z342 87),Z3399,(R Z7413 u92 92),(R u87 Z342 87)⟩,⟨Z1134,(R (R Z4545 u29 29) u93 93),Z1134,Z1134⟩,⟨Z1943,(R (R Z5261 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2575,Z6072,Z2575,Z2575⟩⟩,⟨⟨Z483,Z3606,Z483,Z483⟩,⟨(R Z1275 u29 29),(R (R Z4851 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2078,Z5413,Z2078,Z2078⟩,⟨Z2774,Z6350,Z2774,Z2774⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z2973 124),(R Z6748 u16 16),Z88⟩,⟨Z774,Z3843,Z774,Z774⟩,⟨(R u30 (R (R Z1540 u22 22) u29 29) 30),Z5024,(R u30 (R (R Z1540 u22 22) u29 29) 30),(R u30 (R (R Z1540 u22 22) u29 29) 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5700,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u65 Z239 65),(R u128 Z3244 128),Z7196,(R u65 Z239 65)⟩,⟨Z993,Z4245,Z993,Z993⟩,⟨Z1807,(R Z5158 u78 78),Z1807,Z1807⟩,⟨Z2483,Z5798,Z2483,Z2483⟩⟩,⟨⟨(R Z375 u16 16),Z3462,(R Z7502 u92 92),(R Z375 u16 16)⟩,⟨(R u87 Z1182 87),Z4692,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1985,(R Z5317 u22 22),Z1985,Z1985⟩,⟨Z2634,Z6152,Z2634,Z2634⟩⟩,⟨⟨(R u43 Z519 43),Z3641,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1311,Z4885,Z1311,Z1311⟩,⟨Z2096,(R (R (R Z5454 u22 22) u29 29) u93 93),Z2096,Z2096⟩,⟨Z2792,(R Z6410 u92 92),Z2792,Z2792⟩⟩⟩,⟨⟨⟨Z146,Z2999,Z6800,Z146⟩,⟨(R Z829 u78 78),Z3884,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1616 87),(R Z5061 u78 78),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2314 109),(R (R Z5721 u29 29) u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z286,Z3317,(R Z7308 u16 16),Z286⟩,⟨Z1009,(R (R Z4425 u29 29) u93 93),Z1009,Z1009⟩,⟨Z1859,(R Z5183 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2512 113),Z5871,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z394,Z3510,(R Z7650 u92 92),Z394⟩,⟨(R u87 Z1198 87),(R Z4766 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2021,Z5358,Z2021,Z2021⟩,⟨(R u49 Z2682 49),Z6228,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3682,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1353,(R Z4922 u22 22),Z1353,Z1353⟩,⟨Z2177,(R Z5492 u22 22),Z2177,Z2177⟩,⟨(R u87 Z2833 87),Z6452,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2869,(R Z6546 u92 92),(R u65 Z28 65)⟩,⟨Z618,Z3763,Z618,Z618⟩,⟨Z1398,(R Z4962 u22 22),Z1398,Z1398⟩,⟨(R u43 Z2225 43),(R (R Z5607 u29 29) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z180,Z3105,Z6911,Z180⟩,⟨Z926,Z4108,Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5101 u22 22) u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2335 45),(R (R Z5746 u29 29) u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z326 u23 23),Z3375,(R Z7372 u16 16),(R Z326 u23 23)⟩,⟨(R (R Z1067 u22 22) u29 29),(R (R Z4529 u29 29) u93 93),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1889,Z5235,Z1889,Z1889⟩,⟨(R u49 Z2532 49),Z6020,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨(R u87 Z1237 87),(R Z4808 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2060,Z5385,Z2060,Z2060⟩,⟨Z2751,Z6300,Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2928 113),Z6648,(R u1 Z45 1)⟩,⟨(R Z746 u16 16),Z3813,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1425,(R (R Z5002 u29 29) u93 93),Z1425,Z1425⟩,⟨Z2242,(R (R Z5656 u29 29) u93 93),Z2242,Z2242⟩⟩,⟨⟨(R u1 Z200 1),(R Z3179 u64 64),(R Z7131 u92 92),(R u1 Z200 1)⟩,⟨(R u87 Z969 87),Z4189,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1772,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5773,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3413,(R Z7434 u92 92),(R u87 Z346 87)⟩,⟨(R Z1143 u94 94),(R (R Z4549 u29 29) u93 93),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1956,(R (R Z5266 u29 29) u93 93),Z1956,Z1956⟩,⟨(R u49 Z2588 49),Z6088,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z495,Z3614,Z495,Z495⟩,⟨Z1283,(R (R Z4855 u29 29) u93 93),Z1283,Z1283⟩,⟨Z2082,(R Z5434 u22 22),Z2082,Z2082⟩,⟨Z2778,Z6372,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2982,(R (R Z6769 u16 16) u92 92),(R u1 Z100 1)⟩,⟨Z809,Z3854,Z809,Z809⟩,⟨Z1572,Z5040,Z1572,Z1572⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5708 u29 29) u93 93),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z256,(R u128 Z3292 128),(R Z7238 u92 92),Z256⟩,⟨Z997,Z4262,Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z5163 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2494 49),Z5818,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z380,Z3467,(R Z7526 u92 92),Z380⟩,⟨(R u87 Z1186 87),Z4732,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1991,(R Z5325 u22 22),Z1991,Z1991⟩,⟨Z2651,Z6176,Z2651,Z2651⟩⟩,⟨⟨(R u43 Z528 43),Z3654,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1316,(R (R Z4906 u22 22) u78 78),Z1316,Z1316⟩,⟨Z2100,(R (R (R Z5458 u22 22) u29 29) u93 93),Z2100,Z2100⟩,⟨Z2804,Z6422,Z2804,Z2804⟩⟩⟩,⟨⟨⟨Z155,(R u43 Z3018 43),Z6823,Z155⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z3980 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R Z5076 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2319 109),(R (R Z5726 u29 29) u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3321,(R Z7320 u16 16),(R Z295 u78 78)⟩,⟨Z1018,Z4432,Z1018,Z1018⟩,⟨Z1867,(R Z5189 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2516 113),Z5964,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z399,Z3519,Z7676,Z399⟩,⟨Z1219,Z4782,Z1219,Z1219⟩,⟨Z2043,(R (R Z5364 u29 29) u93 93),Z2043,Z2043⟩,⟨(R u49 Z2694 49),(R Z6244 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z581,Z3707,Z581,Z581⟩,⟨(R Z1358 u94 94),Z4933,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2202,(R Z5499 u22 22),Z2202,Z2202⟩,⟨Z2843,Z6466,Z2843,Z2843⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44548 ok44548)
