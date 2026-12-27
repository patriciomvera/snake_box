import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s15420 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139646433230876) (lf 548869) (lf 548869)) (lf 4228341811) (lf 62129454243913) (lf 13086654492)) (node (node (lf 774698310208405636) (lf 1080980470345105492) (lf 774698310208405636) (lf 774698310208405636)) (lf 44535120453701) (lf 13798732086116386390070) (lf 131948911968291)) (node (node (lf 1261021641035644936) (lf 9371900864724097204300) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 132505178579145) (lf 3547567) (lf 1080943082922737680)) (node (node (lf 1342130965958639626) (lf 6567833605142233874452) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1663131) (lf 3408225) (lf 116554675683352))) (node (node (node (lf 1597587) (lf 1080950779504148510) (lf 1597587) (lf 1597587)) (lf 1564735) (lf 13429788193594314408036) (lf 107212987334686)) (node (node (lf 10671480967) (lf 102261024309300) (lf 10671480967) (lf 10671480967)) (lf 1679437) (lf 8523833403) (lf 109964249792584)) (node (node (lf 10478164980977407000588) (lf 7674485120582419595272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 64327135043605) (lf 3522841) (lf 3624108056)) (node (node (lf 16040419495) (lf 130852622024812) (lf 16040419495) (lf 16040419495)) (lf 794719) (lf 3228021) (lf 11543052316))) (node (node (node (lf 13221798021) (lf 6442876968) (lf 13221798021) (lf 13221798021)) (lf 1564833) (lf 9372026984762366017742) (lf 13087014952)) (node (node (lf 114909770817673) (lf 1135039055815114804) (lf 114909770817673) (lf 114909770817673)) (lf 61028197523471) (lf 140754468946140) (lf 1144030866671910996)) (node (node (lf 319523) (lf 8560081958509419560968) (lf 319523) (lf 319523)) (lf 974871) (lf 3244331) (lf 6442778648)) (node (lf 1450157) (lf 942115) (lf 107214866432035) (lf 116559775957020))) (node (node (node (lf 900799099506311300) (lf 131952938975284) (lf 900799099506311300) (lf 900799099506311300)) (lf 97926681115941660810297348) (lf 16846315699) (lf 107214866432052)) (node (node (lf 83418980840616371454885892) (lf 139646433230902) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 44535523123217) (lf 9408965512754617893054) (lf 954842291477118992)) (node (node (lf 10846928731713944436742) (lf 1153035863212032012) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1777877) (lf 3424585) (lf 6442876952)) (node (lf 1089973376418857106) (lf 7852564517) (lf 107214866432024) (lf 138546787041308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837756396002148382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 855786745484361882) (lf 132506789388489) (lf 107214866432028)) (node (node (lf 1171471) (lf 139649520484448) (lf 1171471) (lf 1171471)) (lf 8560262142083443769540) (lf 17114783975) (lf 138551552344118)) (node (node (lf 1261056275853246472) (lf 1144030862041153620) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 1080978823360118984) (lf 3326223) (lf 954842291477331984)) (node (node (lf 8633913990596238000266) (lf 1153025968144105492) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510321741) (lf 3514795) (lf 138546787385368))) (node (node (node (lf 4630618117) (lf 954849988864278558) (lf 4630618117) (lf 4630618117)) (lf 69823216672799) (lf 69826572574799) (lf 900827138461597726)) (node (node (lf 9346855575561) (lf 1135017065582231604) (lf 9346855575561) (lf 9346855575561)) (lf 100344237589254090412032012) (lf 16980599019) (lf 927853686511222860)) (node (node (lf 10551960982613777399830) (lf 8559955857719852957704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 9003002018649834406084) (lf 3440927) (lf 116553869918232)) (node (node (lf 12819161231) (lf 8560081973902582349860) (lf 12819161231) (lf 12819161231)) (lf 1827023) (lf 3449251) (lf 109955994943516))) (node (node (node (lf 10134560903) (lf 102258474139688) (lf 10134560903) (lf 10134560903)) (lf 17248428193) (lf 62129722695729) (lf 107214867365946)) (node (node (lf 7674638256168252850312) (lf 1080966172666970166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100949364644900102929432590) (lf 69827243729007) (lf 1144046259834699888)) (node (node (lf 1400995) (lf 1153025967338799112) (lf 1400995) (lf 1400995)) (lf 1728663) (lf 3359031) (lf 112161729380376)) (node (lf 1974449) (lf 1925351) (lf 107212047810576) (lf 139649520484380))) (node (node (node (lf 2885787659) (lf 112161729380406) (lf 2885787659) (lf 2885787659)) (lf 112713432342661) (lf 68727329169461) (lf 116561319460916)) (node (node (lf 14228299922) (lf 9298086856935755857978) (lf 14228299922) (lf 14228299922)) (lf 53331750395977) (lf 2105599) (lf 9297870661063897497616)) (node (node (lf 26940786663461) (lf 936836692953399310) (lf 26940786663461) (lf 26940786663461)) (lf 761883) (lf 3457359) (lf 102258474139672)) (node (lf 7852171315) (lf 16443547845) (lf 116561319460888) (lf 1080966172666970140)))) (node (node (node (node (lf 1335429) (lf 86865042898974) (lf 1335429) (lf 1335429)) (lf 9224227823600260169882) (lf 7315742763) (lf 116559171977244)) (node (node (lf 9961376916589078724614) (lf 116553870131252) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 1663051) (lf 2105589) (lf 954870335869190202)) (node (node (lf 3959660571) (lf 936823494854443016) (lf 3959660571) (lf 3959660571)) (lf 1080978823225868432) (lf 3522833) (lf 9297996761853464100880)) (node (node (lf 96768634470540) (lf 1153052356423565332) (lf 96768634470540) (lf 96768634470540)) (lf 8389369941) (lf 3309923) (lf 94568603435036))) (node (node (node (lf 10000343173) (lf 11543167016) (lf 10000343173) (lf 10000343173)) (lf 17114325179) (lf 132507192058063) (lf 1080971123556745246)) (node (node (lf 44531361882121) (lf 1135020364117164084) (lf 44531361882121) (lf 44531361882121)) (lf 990906280989769924) (lf 17114816699) (lf 1144026468625399884)) (node (node (lf 8191075032088930599054) (lf 7674584199774221926408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 729171) (lf 3178789) (lf 139646432673816)) (node (node (lf 855780697633505422) (lf 7010564485504485965872) (lf 855780697633505422) (lf 855780697633505422)) (lf 12986944728738600517712) (lf 3416479) (lf 138546786926620))) (node (node (node (lf 1122313) (lf 102261024309288) (lf 1122313) (lf 1122313)) (lf 614467) (lf 1085498367650955440) (lf 112163273670732)) (node (node (lf 10134659219) (lf 1080976068271767606) (lf 10134659219) (lf 10134659219)) (lf 8781650092566125297806) (lf 14093884494345342271550) (lf 79168327057424)) (node (node (lf 10773348921001831055364) (lf 8781587002582412951560) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 9076798002143725928598) (lf 3244349) (lf 138550008840216)) (node (lf 16174686353) (lf 8929278100447367282850) (lf 1135014318145765392) (lf 6442876956))) (node (node (node (lf 1155085) (lf 138550008840246) (lf 1155085) (lf 1155085)) (lf 8412670172895966150788) (lf 16443662549) (lf 138551552344116)) (node (node (lf 1677910035) (lf 1144016568389992506) (lf 1677910035) (lf 1677910035)) (lf 62128917192777) (lf 17249050865) (lf 918828891647868944)) (node (node (lf 57727649128487) (lf 936826795067047950) (lf 57727649128487) (lf 57727649128487)) (lf 1007643) (lf 3359063) (lf 900822184887795736)) (node (lf 7852171285) (lf 7047274535) (lf 138551552344088) (lf 1135019264605519900)))) (node (node (node (node (lf 1597575) (lf 1134993975837884446) (lf 1597575) (lf 1597575)) (lf 8389042205) (lf 16040943819) (lf 138549404860444)) (node (node (lf 113809185431687) (lf 139646432886836) (lf 113809185431687) (lf 113809185431687)) (lf 99740291179273090748661770) (lf 1908953) (lf 1144021520219095098)) (node (node (lf 12550660251) (lf 122606285127700) (lf 12550660251) (lf 12550660251)) (lf 1728707) (lf 3375385) (lf 86863432089624)) (node (node (lf 12819243175) (lf 114359947591760) (lf 12819243175) (lf 12819243175)) (lf 14832804045) (lf 3285391) (lf 954849988058529820))) (node (node (node (lf 11074117765) (lf 3624304680) (lf 11074117765) (lf 11074117765)) (lf 12819325087) (lf 16175194319) (lf 13086654504)) (node (node (lf 88520417992845) (lf 1144030862041055284) (lf 88520417992845) (lf 88520417992845)) (lf 990906280989720716) (lf 8389566573) (lf 1135020368882270286)) (node (node (lf 8191210140077751713934) (lf 8560036922513145774088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 680007) (lf 3162407) (lf 954849988058529816)) (node (node (lf 1450033) (lf 1153052359644790852) (lf 1450033) (lf 1450033)) (lf 843877) (lf 3473791) (lf 102266124582940))) (node (node (node (lf 40133852274697) (lf 102266124582964) (lf 40133852274697) (lf 40133852274697)) (lf 1613893) (lf 8255348851) (lf 139651064365182)) (node (node (lf 29139004497941) (lf 1135023662652096566) (lf 29139004497941) (lf 29139004497941)) (lf 44535523156041) (lf 9445881521099734106334) (lf 94567663894544)) (node (node (lf 125355869642914) (lf 140748226920460) (lf 125355869642914) (lf 125355869642914)) (lf 6510288969) (lf 3178821) (lf 109955995041816)) (node (lf 92487031319405306755432466) (lf 7852630117) (lf 13086556184) (lf 113254932594716))) (node (node (node (lf 112709673787531) (lf 954875282731991116) (lf 112709673787531) (lf 112709673787531)) (lf 15503843527) (lf 16443547861) (lf 112163272884278)) (node (node (lf 3691241495) (lf 1135017065582428232) (lf 3691241495) (lf 3691241495)) (lf 132505178595533) (lf 3227907) (lf 900799095143563280)) (node (node (lf 57727112224777) (lf 1071944682177413140) (lf 57727112224777) (lf 57727112224777)) (lf 1810587) (lf 3490139) (lf 1135009369000722456)) (node (lf 11437512784544503578662) (lf 16040911015) (lf 13086556188) (lf 1080980466318344220))))) (node (node (node (node (node (lf 90119) (lf 1135039055815114780) (lf 90119) (lf 90119)) (lf 4228341803) (lf 16175145191) (lf 10939187228)) (node (node (lf 918813498284261508) (lf 1135023665873649748) (lf 918813498284261508) (lf 918813498284261508)) (lf 40136939708425) (lf 2089207) (lf 131952334995510)) (node (node (lf 10330573011789929414664) (lf 1135020364117311566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 114912724066449) (lf 3178765) (lf 1134986279256490000)) (node (node (lf 10994736881380117200906) (lf 1153018271562596372) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2056347) (lf 3440993) (lf 1080980466318344216))) (node (node (node (lf 7158066364012550996100) (lf 1134993975837900830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638576148511) (lf 13429788191944845590604) (lf 89620801306654)) (node (node (lf 13892837519) (lf 1080966172666970164) (lf 13892837519) (lf 13892837519)) (lf 42336231399437) (lf 114248139091603013227069498) (lf 1080973874818842696)) (node (node (lf 1302559) (lf 720657313366704136) (lf 1302559) (lf 1302559)) (lf 102762089264516544363790356) (lf 3391773) (lf 102258473926680)) (node (node (lf 12819193999) (lf 140753461575790) (lf 12819193999) (lf 12819193999)) (lf 778319) (lf 3277173) (lf 3489988636))) (node (node (node (lf 7231862348606289805445) (lf 131948911951912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450145) (lf 1974385) (lf 131954482479144)) (node (node (lf 6493974569610265067656) (lf 1144052852273938484) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 100949364644900102929465414) (lf 139105000128732) (lf 138551552344160)) (node (node (lf 352291) (lf 7674647250169005228040) (lf 352291) (lf 352291)) (lf 103367511432038938879508502) (lf 3326251) (lf 11543150616)) (node (lf 11879686289) (lf 106994141370981130044981282) (lf 107212047581200) (lf 11543511068))) (node (node (node (lf 109960827576454) (lf 138550008840244) (lf 109960827576454) (lf 109960827576454)) (lf 97926681115943859833552900) (lf 2007157) (lf 109964249595956)) (node (node (lf 83418980840616371656237060) (lf 1135039055815114806) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 62128917192783) (lf 17249067261) (lf 1134986279256293392)) (node (node (lf 10847144912192706764834) (lf 1153052355886694412) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 1777865) (lf 3342667) (lf 131948911951896)) (node (lf 1089973376418857106) (lf 16443580645) (lf 109964249595928) (lf 139646432886812)))) (node (node (node (node (lf 1106053) (lf 94568603615262) (lf 1106053) (lf 1106053)) (lf 1126004372998078634) (lf 15638241481) (lf 109964249595932)) (node (node (lf 43431850270731) (lf 1135039059036438640) (lf 43431850270731) (lf 43431850270731)) (lf 7969930299079227113608) (lf 17249001717) (lf 139651063988278)) (node (node (lf 2080612379) (lf 9372081013107238862932) (lf 2080612379) (lf 2080612379)) (lf 941365585509941392) (lf 3375377) (lf 1080943082922754064)) (node (node (lf 97318390292645) (lf 8781532965983954173972) (lf 97318390292645) (lf 97318390292645)) (lf 8389402717) (lf 3539297) (lf 1135039055815114776))) (node (node (node (lf 2483200005) (lf 9298113863140357341214) (lf 2483200005) (lf 2483200005)) (lf 1432179320012849182) (lf 140203907735787) (lf 918841536971112478)) (node (node (lf 26939175854093) (lf 954875276826345524) (lf 26939175854093) (lf 26939175854093)) (lf 100344827885064449117683724) (lf 16980598971) (lf 954875284275494988)) (node (node (lf 10551960982613777399822) (lf 1153002877594271752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8117540287063797563540) (lf 3473695) (lf 6442680344)) (node (node (lf 16040583335) (lf 1153019372147982372) (lf 16040583335) (lf 16040583335)) (lf 2089183) (lf 3187075) (lf 116553870016540))) (node (node (node (lf 11208351879) (lf 6442893352) (lf 11208351879) (lf 11208351879)) (lf 140750240481440) (lf 13577312605488510992464) (lf 112161729380387)) (node (node (lf 1543675923) (lf 1135009369000722486) (lf 1543675923) (lf 1543675923)) (lf 131405532717199) (lf 14093884496544902529118) (lf 1144052856904466556)) (node (node (lf 1466531) (lf 7674728314962298044424) (lf 1466531) (lf 1466531)) (lf 2023623) (lf 3424567) (lf 113261241024536)) (node (lf 16174686353) (lf 1892547) (lf 107212047826960) (lf 3624304668))) (node (node (node (lf 1812062219) (lf 116559775957046) (lf 1812062219) (lf 1812062219)) (lf 125908377215173) (lf 13724936101522781798452) (lf 13087014964)) (node (node (lf 116558232961156) (lf 954865382027067450) (lf 116558232961156) (lf 116558232961156)) (lf 44535388905489) (lf 17249067249) (lf 79168327188496)) (node (node (lf 22542605918217) (lf 1098966279539032078) (lf 22542605918217) (lf 22542605918217)) (lf 679963) (lf 3539279) (lf 116553870131224)) (node (lf 64324987412517) (lf 16443547813) (lf 13087014936) (lf 1135009369000722460)))) (node (node (node (node (lf 1597573) (lf 837756396002246686) (lf 1597573) (lf 1597573)) (lf 3959857181) (lf 8255299691) (lf 116561319460892)) (node (node (lf 9961593097067773902854) (lf 6442893364) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 5302231115) (lf 2007273) (lf 107214866743354)) (node (node (lf 3959676955) (lf 950373879711924232) (lf 3959676955) (lf 3959676955)) (lf 696403) (lf 3391763) (lf 954842292282884112)) (node (node (lf 11879669927) (lf 140748495519780) (lf 11879669927) (lf 11879669927)) (lf 6241820701) (lf 3178861) (lf 86864908501020))) (node (node (node (lf 11074084997) (lf 102266124582952) (lf 11074084997) (lf 11074084997)) (lf 1564831) (lf 16175194343) (lf 1134996726899245086)) (node (node (lf 10035389073414974177288) (lf 116554675683380) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8117504253868195217548) (lf 16846315707) (lf 954876383787122766)) (node (node (lf 8191210140627843104918) (lf 8560027915313891016712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 729159) (lf 3195173) (lf 94568603435032)) (node (node (lf 1071961176731369638) (lf 8781587024572645507120) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1585320401457348696) (lf 3359103) (lf 139646432772124))) (node (node (node (lf 13745036271623) (lf 1144016568389681192) (lf 13745036271623) (lf 13745036271623)) (lf 1614019) (lf 1153054011731607728) (lf 113262785298510)) (node (node (lf 12013707411) (lf 1080977167783411766) (lf 12013707411) (lf 12013707411)) (lf 8781650092566125265038) (lf 115457101795695841518534718) (lf 954842291477086224)) (node (node (lf 88255274414891845003001860) (lf 9002947931467330224136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6510288981) (lf 3244351) (lf 139649520484376)) (node (lf 1466419) (lf 1876069) (lf 1144021517400522768) (lf 138546787024924))) (node (node (node (lf 42333143965709) (lf 954865387127341114) (lf 42333143965709) (lf 42333143965709)) (lf 1630279) (lf 139104664576213) (lf 139651063988276)) (node (node (lf 2080579607) (lf 9298239979323086733370) (lf 2080579607) (lf 2080579607)) (lf 53331750363153) (lf 2105585) (lf 954857688666898448)) (node (node (lf 57727112241161) (lf 8781587005880947834894) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608356753915930) (lf 3424599) (lf 918836583665713176)) (node (lf 64324987297813) (lf 7986864231) (lf 139651063988248) (lf 1135020364117164060)))) (node (node (node (node (lf 1204363) (lf 1144001175226843166) (lf 1204363) (lf 1204363)) (lf 173726729928732) (lf 16040943787) (lf 138551552344092)) (node (node (lf 10671497359) (lf 900822184887795764) (lf 10671497359) (lf 10671497359)) (lf 13893214411) (lf 1153056760913527000) (lf 918844288233209928)) (node (node (lf 12550627475) (lf 104464342736958) (lf 12550627475) (lf 12550627475)) (lf 1990867) (lf 3408153) (lf 2684583960)) (node (node (lf 12819243151) (lf 1098992669026058320) (lf 12819243151) (lf 12819243151)) (lf 16980353237) (lf 3375473) (lf 86867861291036))) (node (node (node (lf 13221601413) (lf 102258474123304) (lf 13221601413) (lf 13221601413)) (lf 17114325179) (lf 17114718443) (lf 107214866432040)) (node (node (lf 97317584773261) (lf 131948912312372) (lf 97317584773261) (lf 97317584773261)) (lf 44535523139655) (lf 1153060609606975708) (lf 116561319559252)) (node (node (lf 10805829777) (lf 1153012773199069192) (lf 10805829777) (lf 10805829777)) (lf 679959) (lf 3211559) (lf 1134993975837704216)) (node (node (lf 62125695639569) (lf 1071971067906326608) (lf 62125695639569) (lf 62125695639569)) (lf 876645) (lf 3506559) (lf 109962706092060))) (node (node (node (lf 40134926016521) (lf 112161729380404) (lf 40134926016521) (lf 40134926016521)) (lf 46734412161093) (lf 7852679219) (lf 10939187252)) (node (node (lf 46731190542357) (lf 1144030862041055286) (lf 46731190542357) (lf 46731190542357)) (lf 53331750412365) (lf 9445881521099733975230) (lf 79168327090192)) (node (node (lf 1026915284114751620) (lf 7674728317161321299980) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510288921) (lf 3227973) (lf 112155286732824)) (node (lf 102266595197074) (lf 7315693637) (lf 10939170840) (lf 116553870131228))) (node (node (node (lf 95117487743109) (lf 1080976072298594380) (lf 95117487743109) (lf 95117487743109)) (lf 13893165191) (lf 8523800691) (lf 113262784528438)) (node (node (lf 10671546515) (lf 9298086866831360507980) (lf 10671546515) (lf 10671546515)) (lf 114912858316945) (lf 3252619) (lf 927820693310439440)) (node (node (lf 57727649128457) (lf 140748226986004) (lf 57727649128457) (lf 57727649128457)) (lf 2056403) (lf 3539291) (lf 1144016568389681176)) (node (lf 11437512784544503578646) (lf 16577781927) (lf 11544059932) (lf 1135023662652096540))))) (node (node (node (node (node (lf 155655) (lf 1144046255204073500) (lf 155655) (lf 155655)) (lf 3959840811) (lf 132506789404873) (lf 13086670876)) (node (node (lf 918828891648401546) (lf 1144030865128407124) (lf 918828891648401546) (lf 918828891648401546)) (lf 44535120437257) (lf 2023655) (lf 131948912074806)) (node (node (lf 1261056275853262868) (lf 9298239990318203011150) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 132505178579089) (lf 3244301) (lf 1143993478645448720)) (node (node (lf 12550774955) (lf 7010564470111323176980) (lf 12550774955) (lf 12550774955)) (lf 9224371956932425629850) (lf 3473761) (lf 1135023662652096536))) (node (node (node (lf 1089541) (lf 837756398552432670) (lf 1089541) (lf 1089541)) (lf 69823216705591) (lf 1957999) (lf 107212987351070)) (node (node (lf 7600770206283894702214) (lf 1135009369000722484) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 51132458639373) (lf 17114833147) (lf 1135017070347386952)) (node (node (lf 34636696870927) (lf 6493920521460625080328) (lf 34636696870927) (lf 34636696870927)) (lf 102762974726248130400632852) (lf 3359007) (lf 112155286536216)) (node (node (lf 16040583339) (lf 6494001601647080685604) (lf 16040583339) (lf 16040583339)) (lf 1040479) (lf 3211639) (lf 3624206364))) (node (node (node (lf 1006706695) (lf 138546787024936) (lf 1006706695) (lf 1006706695)) (lf 2105521) (lf 62129856946225) (lf 11544059956)) (node (node (lf 7674638247921714299016) (lf 954865381221548086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100948774286038799349235726) (lf 140754468896988) (lf 139651063988320)) (node (node (lf 1351843) (lf 1153019370268934152) (lf 1351843) (lf 1351843)) (lf 1777815) (lf 3211569) (lf 11543167000)) (node (lf 16174686381) (lf 1892581) (lf 107212047613968) (lf 131952938975260))) (node (node (node (lf 109960827576452) (lf 139649520484404) (lf 109960827576452) (lf 109960827576452)) (lf 117111747322053) (lf 68727329415253) (lf 112163272884276)) (node (node (lf 10000416900) (lf 1144046255204073526) (lf 10000416900) (lf 10000416900)) (lf 53331750412305) (lf 17249067261) (lf 1143993478645252112)) (node (node (lf 10847144904496058220550) (lf 720657313769357326) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 761931) (lf 3391821) (lf 138546787024920)) (node (lf 3557187621) (lf 15638241477) (lf 112163272884248) (lf 954865381221548060)))) (node (node (node (node (lf 1138821) (lf 94568603631646) (lf 1138821) (lf 1138821)) (lf 1126004372998078618) (lf 16175145161) (lf 112163272884252)) (node (node (lf 43431850270727) (lf 102258474139700) (lf 43431850270727) (lf 43431850270727)) (lf 8560262138234951729288) (lf 17249001705) (lf 900827140340645946)) (node (node (lf 1946378259) (lf 1135039055815114848) (lf 1946378259) (lf 1946378259)) (lf 1080978823360118928) (lf 3440913) (lf 1134986279256506384)) (node (node (lf 97318390243469) (lf 8781587009179482718228) (lf 97318390243469) (lf 97318390243469)) (lf 6510321693) (lf 3162467) (lf 1144052852273938456))) (node (node (node (lf 4630814725) (lf 1134993975838244894) (lf 4630814725) (lf 4630814725)) (lf 1564859) (lf 16175194347) (lf 954870333990141982)) (node (node (lf 44531361898509) (lf 1135019264605519924) (lf 44531361898509) (lf 44531361898509)) (lf 100344827939109294114947084) (lf 17114816755) (lf 1080976073842098252)) (node (node (lf 10551960982613777367054) (lf 6125057697579801018376) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 9003002018649834406036) (lf 3490079) (lf 131948911755288)) (node (node (lf 16040386703) (lf 1153055656032239652) (lf 16040386703) (lf 16040386703)) (lf 1826975) (lf 3195259) (lf 6442778652))) (node (node (node (lf 11208417415) (lf 131948911968296) (lf 11208417415) (lf 11208417415)) (lf 1597507) (lf 13577312605488242360368) (lf 112161730093132)) (node (node (lf 1812111379) (lf 1080973869248479286) (lf 1812111379) (lf 1812111379)) (lf 8781650092566125297862) (lf 14093884496544902398014) (lf 79166716444688)) (node (node (lf 10773132748219717271556) (lf 8560226073697495678984) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1630359) (lf 3506487) (lf 116559775957016)) (node (lf 11879686289) (lf 1925315) (lf 878304191582781456) (lf 102258474123292))) (node (node (node (lf 2885804043) (lf 11543511094) (lf 2885804043) (lf 2885804043)) (lf 117111478853765) (lf 112434676543674628493180980) (lf 131954482479156)) (node (node (lf 14228299908) (lf 1080966172667281466) (lf 14228299908) (lf 14228299908)) (lf 62128917192781) (lf 17249050865) (lf 94567664091152)) (node (node (lf 57727112241189) (lf 140748226936846) (lf 57727112241189) (lf 57727112241189)) (lf 1007691) (lf 3391829) (lf 131948911968280)) (node (lf 3557072917) (lf 15369543845) (lf 131954482479128) (lf 1144016568389681180)))) (node (node (node (node (lf 1138823) (lf 954849988058710046) (lf 1138823) (lf 1138823)) (lf 8389091381) (lf 7449960491) (lf 13087014940)) (node (node (lf 87420906365067) (lf 131948911968308) (lf 87420906365067) (lf 87420906365067)) (lf 7181295691) (lf 17248887001) (lf 1080971125435793466)) (node (node (lf 10671579283) (lf 936823495659749384) (lf 10671579283) (lf 10671579283)) (lf 679955) (lf 3424531) (lf 1134986279256850448)) (node (node (lf 12819243179) (lf 140749300826160) (lf 12819243179) (lf 12819243179)) (lf 6241755165) (lf 3244397) (lf 86865042718748))) (node (node (node (lf 13221568645) (lf 11543511080) (lf 13221568645) (lf 13221568645)) (lf 2089151) (lf 140203907735759) (lf 1135014319085289502)) (node (node (lf 10035389090457605750792) (lf 1080980466318344244) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 936861435992506508) (lf 16846250171) (lf 113262784675918)) (node (node (lf 8191210140627843104910) (lf 6494001586253917896712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 974937) (lf 3227941) (lf 86864908501016)) (node (node (lf 1071961176731369614) (lf 1153055656971763762) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 1585320401457348688) (lf 3383707) (lf 11543150620))) (node (node (node (lf 13745036271621) (lf 138546787385384) (lf 13745036271621) (lf 13745036271621)) (lf 1630403) (lf 1153054011328954544) (lf 131954482970736)) (node (node (lf 12013723795) (lf 116554675683382) (lf 12013723795) (lf 12013723795)) (lf 8781650092016033906830) (lf 141304358985975) (lf 1134986279256260624)) (node (node (lf 10773348927598900822020) (lf 1153035862943596552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 5973385289) (lf 3350935) (lf 3624304664)) (node (lf 32439284441139) (lf 7047258181) (lf 13086457880) (lf 139646432870428))) (node (node (node (lf 9887797105876965343236) (lf 102266124894266) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 5302198343) (lf 16980549861) (lf 107214866432054)) (node (node (lf 1677910023) (lf 9372080998813587701818) (lf 1677910023) (lf 1677910023)) (lf 62128917192721) (lf 3162371) (lf 79168461504528)) (node (node (lf 26940786647049) (lf 1153035863346249742) (lf 26940786647049) (lf 26940786647049)) (lf 1810635) (lf 3359067) (lf 954865381221548056)) (node (lf 34638307680295) (lf 7449927719) (lf 107212987154460) (lf 1144027563506122780)))) (node (node (node (node (lf 1597579) (lf 837756396002263070) (lf 1597579) (lf 1597579)) (lf 173731159162932) (lf 15772246187) (lf 139651063988252)) (node (node (lf 113810124972175) (lf 927843783054671924) (lf 113810124972175) (lf 113810124972175)) (lf 13893197963) (lf 2056315) (lf 927851487487967304)) (node (node (lf 837756402512576650) (lf 140751447679056) (lf 837756402512576650) (lf 837756402512576650)) (lf 1728659) (lf 3424537) (lf 11542954008)) (node (node (lf 16040583345) (lf 140751448309840) (lf 16040583345) (lf 16040583345)) (lf 16980353229) (lf 3482023) (lf 1134993975837704220))) (node (node (node (lf 11074183301) (lf 113254932578344) (lf 11074183301) (lf 11074183301)) (lf 140200551866527) (lf 17114718439) (lf 109964249595944)) (node (node (lf 114909770817677) (lf 138546787385396) (lf 114909770817677) (lf 114909770817677)) (lf 44535523106831) (lf 140754468946164) (lf 1080980471888609364)) (node (node (lf 10805821584) (lf 7674611221371986198536) (lf 10805821584) (lf 10805821584)) (lf 974919) (lf 3162411) (lf 11543052312)) (node (node (lf 167129056083984) (lf 1153052360450097232) (lf 167129056083984) (lf 167129056083984)) (lf 876647) (lf 3539327) (lf 112161729380380))) (node (node (node (lf 40134926082057) (lf 116559775957044) (lf 40134926082057) (lf 40134926082057)) (lf 46734143692805) (lf 16443662515) (lf 13086670900)) (node (node (lf 46732801155093) (lf 131948912312374) (lf 46732801155093) (lf 46732801155093)) (lf 44535523155985) (lf 9445881521099197104318) (lf 79168461307920)) (node (node (lf 125355399856260) (lf 936825695555420172) (lf 125355399856260) (lf 125355399856260)) (lf 5973286937) (lf 3260741) (lf 113254932578328)) (node (lf 133053390676130) (lf 7315693605) (lf 13086654488) (lf 6442893340))) (node (node (node (lf 112709673787525) (lf 954876382243618894) (lf 112709673787525) (lf 112709673787525)) (lf 8486430125394151096454) (lf 8523800679) (lf 116561319460918)) (node (node (lf 10671546503) (lf 954875277631717452) (lf 10671546503) (lf 10671546503)) (lf 114912858284177) (lf 3293443) (lf 954842291477315600)) (node (node (lf 1342104577679573002) (lf 6493992585651732906004) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 1728667) (lf 3318163) (lf 954875276826345496)) (node (lf 11437512780695877238806) (lf 15503777959) (lf 13087637532) (lf 1144030862041055260))))) (node (node (node (node (node (lf 155659) (lf 1144052852273938460) (lf 155659) (lf 155659)) (lf 8254873651) (lf 15638257865) (lf 102265520603164)) (node (node (lf 918828891648401540) (lf 138550008840288) (lf 918828891648401540) (lf 918828891648401540)) (lf 99135164195684672269221896) (lf 17114783987) (lf 131954482479158)) (node (node (lf 1261056275853262856) (lf 1135023662652194900) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 132505178546321) (lf 3244303) (lf 837748699420868624)) (node (node (lf 15772115115) (lf 1153019371074240532) (lf 15772115115) (lf 15772115115)) (lf 6510321749) (lf 3490145) (lf 1144030862041055256))) (node (node (node (lf 4630585349) (lf 9297996769550045495326) (lf 4630585349) (lf 4630585349)) (lf 69823216705567) (lf 69826572574827) (lf 878304192522305566)) (node (node (lf 1187857) (lf 1144016568389681204) (lf 1187857) (lf 1187857)) (lf 59928551661581) (lf 16980599027) (lf 1144024269602144328)) (node (node (lf 10551960965571011592206) (lf 7674512142180183867400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 134704470204565) (lf 3408159) (lf 113254932381720)) (node (node (lf 16040419471) (lf 8560036937906308562980) (lf 16040419471) (lf 16040419471)) (lf 778271) (lf 3252619) (lf 102258474024988))) (node (node (node (lf 2617368583) (lf 139646432870440) (lf 2617368583) (lf 2617368583)) (lf 2105505) (lf 62129856913457) (lf 13087637558)) (node (node (lf 7674638256168252850316) (lf 102261024309302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100949364644900102929465358) (lf 2089087) (lf 1135039060579942512)) (node (node (lf 1368227) (lf 7674701293364533772296) (lf 1368227) (lf 1368227)) (lf 2023635) (lf 3162419) (lf 102266124582936)) (node (lf 1450129) (lf 1990885) (lf 878288798419763216) (lf 138550008840220))) (node (node (node (lf 1006739467) (lf 102266124582966) (lf 1006739467) (lf 1006739467)) (lf 125907840344261) (lf 68727329300565) (lf 113262784528436)) (node (node (lf 116558232961156) (lf 7822338323837052616762) (lf 116558232961156) (lf 116558232961156)) (lf 62127843434513) (lf 17249067249) (lf 711647909451644944)) (node (node (lf 126455045701766) (lf 882793497424855054) (lf 126455045701766) (lf 126455045701766)) (lf 1007709) (lf 3359055) (lf 139646432870424)) (node (lf 3557187605) (lf 15638241445) (lf 113262784528408) (lf 102261024309276)))) (node (node (node (node (lf 1204357) (lf 954857689606422558) (lf 1204357) (lf 1204357)) (lf 1126004372998013082) (lf 7449976939) (lf 113262784528412)) (node (node (lf 43432789811215) (lf 113254932594740) (lf 43432789811215) (lf 43432789811215)) (lf 8560262142083443769480) (lf 17248985321) (lf 918841538850160698)) (node (node (lf 1946378251) (lf 1144052852273938528) (lf 1946378251) (lf 1946378251)) (lf 1080978823360086160) (lf 3457297) (lf 837748701971038224)) (node (node (lf 96768634470564) (lf 1153035863748902932) (lf 96768634470564) (lf 96768634470564)) (lf 6241820749) (lf 3228003) (lf 86864103194652))) (node (node (node (lf 9463472261) (lf 11543150632) (lf 9463472261) (lf 9463472261)) (lf 12819325087) (lf 140203907735783) (lf 107212987695134)) (node (node (lf 44531361898505) (lf 954876376337989684) (lf 44531361898505) (lf 44531361898505)) (lf 100344827939109294114897932) (lf 17114816747) (lf 1135019269370642508)) (node (node (lf 86441664369572064459407374) (lf 6493992579054663139336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 9002984002601856041108) (lf 3522847) (lf 138546786828312)) (node (node (lf 16040583311) (lf 8560081975002093977638) (lf 16040583311) (lf 16040583311)) (lf 12986944728738600517712) (lf 3219847) (lf 131948911853596))) (node (node (node (lf 13356032135) (lf 138546787041320) (lf 13356032135) (lf 13356032135)) (lf 565315) (lf 1153054011731804336) (lf 112161729380419)) (node (node (lf 82814444134824463330082835) (lf 954875276826345526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8191291231262545068174) (lf 14093884496544365527102) (lf 94567663861776)) (node (node (lf 10773348927599102173218) (lf 936823496532164616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 2023575) (lf 3522871) (lf 11543511064)) (node (lf 16174686381) (lf 1990851) (lf 918841536031588368) (lf 116553870114844))) (node (node (node (lf 13624270987) (lf 131952938975286) (lf 13624270987) (lf 13624270987)) (lf 125908377247941) (lf 16980549875) (lf 138549404860468)) (node (node (lf 1237015) (lf 1135009369001033786) (lf 1237015) (lf 1237015)) (lf 53331750395921) (lf 2105597) (lf 94567664107536)) (node (node (lf 26940786663433) (lf 7674638246268285353998) (lf 26940786663433) (lf 26940786663433)) (lf 614427) (lf 3424597) (lf 138546787041304)) (node (lf 7852171301) (lf 7449944167) (lf 138549404860440) (lf 954875276826345500)))) (node (node (node (node (lf 1204359) (lf 86867861471262) (lf 1204359) (lf 1204359)) (lf 8389091357) (lf 16846282987) (lf 131954482479132)) (node (node (lf 87420906365063) (lf 138546787041332) (lf 87420906365063) (lf 87420906365063)) (lf 5302214667) (lf 2105577) (lf 1135014320964337722)) (node (node (lf 10671579275) (lf 1004417075240370184) (lf 10671579275) (lf 10671579275)) (lf 1745107) (lf 3227925) (lf 9372080975723843518480)) (node (node (lf 16040468651) (lf 855781796473192498) (lf 16040468651) (lf 16040468651)) (lf 8389369885) (lf 3342701) (lf 837756396002066460))) (node (node (node (lf 10000375941) (lf 139649520484392) (lf 10000375941) (lf 10000375941)) (lf 17114325151) (lf 17114734831) (lf 1144021518340046878)) (node (node (lf 10035389090457605734408) (lf 1135023662652096564) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 990904631520952460) (lf 2072701) (lf 1135020366734786638)) (node (node (lf 8191210140627843072142) (lf 7674593206973476683784) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 729111) (lf 3260709) (lf 837756396002066456)) (node (node (lf 1071961176731336846) (lf 140750239924286) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1585320401457315920) (lf 3441023) (lf 11543167004))) (node (node (node (lf 22541666230281) (lf 11543167028) (lf 22541666230281) (lf 22541666230281)) (lf 1663171) (lf 1990771) (lf 138551552737404)) (node (node (lf 1220629) (lf 1080980466318344246) (lf 1220629) (lf 1220629)) (lf 1712209) (lf 140204578824383) (lf 79167521783824)) (node (node (lf 94569074278532) (lf 87970326347788) (lf 94569074278532) (lf 94569074278532)) (lf 5973385241) (lf 3547567) (lf 102258474123288)) (node (lf 92484965266054652776169490) (lf 7047258149) (lf 107212987154456) (lf 102258474139676))) (node (node (node (lf 9887797112474035109892) (lf 1135017068803883080) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 13893181639) (lf 16980549845) (lf 109964249595958)) (node (node (lf 3691192343) (lf 9298086864632337252424) (lf 3691192343) (lf 3691192343)) (lf 114912858317001) (lf 3187075) (lf 837748699420852240)) (node (node (lf 57727649128485) (lf 855771900063236116) (lf 57727649128485) (lf 57727649128485)) (lf 2056413) (lf 3391835) (lf 102261024309272)) (node (lf 11437260579116744491030) (lf 15638257831) (lf 10939072540) (lf 116554675683356)))) (node (node (node (node (lf 1335443) (lf 954849988058726430) (lf 1335443) (lf 1335443)) (lf 173731159113756) (lf 68727060930637) (lf 107213927727134)) (node (node (lf 10671480971) (lf 954865381221548084) (lf 10671480971) (lf 10671480971)) (lf 8634004080183119200394) (lf 8523849851) (lf 954873085252239432)) (node (node (lf 1946329101) (lf 7674476113383164837896) (lf 1946329101) (lf 1946329101)) (lf 1744981) (lf 3473689) (lf 3489890328)) (node (node (lf 12819194023) (lf 140753058922600) (lf 12819194023) (lf 12819194023)) (lf 138553297895628) (lf 3506545) (lf 1144001175226662940))) (node (node (node (lf 13221666949) (lf 116553870114856) (lf 13221666949) (lf 13221666949)) (lf 17114325151) (lf 17114718415) (lf 116561319460904)) (node (node (lf 97317584773257) (lf 139646433230900) (lf 97317584773257) (lf 97317584773257)) (lf 61028197556295) (lf 1153060609606975708) (lf 1135023667417153620)) (node (node (lf 303139) (lf 7674638242969750470664) (lf 303139) (lf 303139)) (lf 581655) (lf 3195179) (lf 3489988632)) (node (lf 167133284016168) (lf 942187) (lf 13086670883) (lf 113261241024540))) (node (node (node (lf 79174032212100) (lf 11543511092) (lf 79174032212100) (lf 79174032212100)) (lf 97926681079912863791333380) (lf 16577880243) (lf 102265520603188)) (node (node (lf 46732801187861) (lf 138546787385398) (lf 46732801187861) (lf 46732801187861)) (lf 53331750412361) (lf 9445881518900173848766) (lf 837748699420655632)) (node (node (lf 1368103) (lf 8781587004781436207116) (lf 1368103) (lf 1368103)) (lf 14564368585) (lf 3342661) (lf 116553870114840)) (node (lf 133052920774802) (lf 7852564549) (lf 13086670872) (lf 131948911968284))) (node (node (node (lf 112711552868493) (lf 116559776055380) (lf 112711552868493) (lf 112711552868493)) (lf 1646665) (lf 8523800631) (lf 13087014966)) (node (node (lf 86871553228934) (lf 9298113888429124780108) (lf 86871553228934) (lf 86871553228934)) (lf 132505178595473) (lf 3326211) (lf 79171280076816)) (node (node (lf 1342130966965346338) (lf 1153011674492731412) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 2056395) (lf 3375457) (lf 1135020364117164056)) (node (lf 1531963) (lf 1908841) (lf 10939170844) (lf 138546787385372))))))
set_option maxRecDepth 524288 in
private def p15420 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x151c0b0800503ad00b601281411285000e0008947004a08044a140018006000449e4003800600a44988195033e24fc0b489368003000c0148931027e00042d38541009e24fc0b48937035606a40a64001800600944a18029126214d42c7802d00d206640ce893712a205b420a83f5129a050c09f81eb08b600040aa4069805a000c0148931027e24fc0b48177126e25340d581a912a2248403685430aaa165c4a780810972050a016c029034624c2001c025128600a4498813f000624dc0cf81ab035224f44a8892100da15042d38535010d000e0128943005224c40f28069127a00a44988047005a14c449085ab035e000a000c001078501a60128943034a25441fa80690a7216ac2988025128600a4498808783ca011a027c19d019a00a4498813f0336013a042c085001a021a027c04f124105364a8892100db10540274047805224c409f806c805b011c09f814d02ca0ee41de814f005a013a0a6c13f0a7214ec2d585af0a6214fc0a783bb009d01b60d1814e809f01b40c0402580560092016c18b0a6100ae1228954804b24fc0148931004a05a449b814b02ee25341fb8167009a013c00b8913122e077c22f849906a100960158025127e00ac0a58913122e06844a8814d088e25340f08954804b24f401285310b5614f4016806d124206b40d48951128e10544e0414d804a14cc0ac81be805b00a4498813f030205f420a820303062542015c02b0b5614c4012c029126204fc0a68953129e0f740a7815113d2009401680d302c6252a0a6c13f07c207bc0a7400392a20fd420a80028103253c4a889c5081e1082015c14b0056076c0ef845d12a600a449883e1027e07bc0a785350b4e15444a781ff09720872015c53d127e052c0148931027e006c007802101a6249c01581a7010207741e3845708ba254c1f081f302a614d429b85a70b3216542d18029126207cc1f0894f0972065c211408183fe00a44988927005604fc0bf893d13d2053429985350b5e169c2a28551037a086c053811f123e061404041a7805224c429c8937027e0ef40b28047034e24820bec13f02f9069e4a78411081e24f40d3895083470f841eb82b512a5064e24b895482c70c9c07541438926254a0a0c02903ca24c2071c04f02cd000e0a185390a7a0594001818081c3254422381be819b10544a840cb89ea0022034c14102c605940fa8047128e068c49040298326254c01480250072010401e891f1296249c03484b9129d01a608f8069122a244410f832107be093c2a884fb0a2e156c2d080e101c60984131846d019603341ae82a5054611641b9857b04e3041c2808520832f11b41508196805300a40a2815d07ce253413884f308a909c60c98953129e12e4014893f089201a4460820589de07c625e8377098907861fb8167009a013c24a848d06a1065e18f832104e2252a0c6c5990b45060e0d5894682b316bc2a2415787d605140ac4069830601a40a28157127a08144a181ff03ba076c22e80d312a607c44934183828624f40abc2b902ae07844a9406982b6252c1278145129e0ae44a983d907a6055c0f0893d031a05740128039007a247c4938069054e27bc0c58182831b0ae44a9815703c224f44a783d9005224fc1f3894d089212e44e8859309ee14f40c6415b828a01040cb4157929e00a449f814502b605640ab894b07ce00e44a6891f00ee1124153887b0de20f540d6845087a70ae44a9894f005224fc0a2840f0822254449e81e102b6055c4a58039123e01dc0d382a70de107860a281e903e2250c493803d01a605741e3818503c10ae60a283eb02ba003c01e8927028a079c4a1845d03bd0ad64a6848f12a9064e2488954831b05fc208894e805300a40c9418b8b5614f203bc2b906ea0ad2014c145031a062c4a7891f127a01dc014894b032f0fb40ae4029831a247c014894f054e0f6c127818b127a01dc0348411028605140ae83c707d6254c25c84230b26165427b84fb0a7a156c0c1826303fe0814190894307e2249a03bc0690822050c0a2800f004a010401e894b124e093c1ed82a7023e01dc281850509ee13ec29e855b0306098c0ff82050642250c4a9845d03c1064e0a2815b1296192c0ac803d124e00e448f8025001e093c0a283c707a60f9c1f5894d129e254c153832104c615642ad84f709f616342828193127a01a408f80768327065c0c98951126e103c1f781410786116c0ef89428c9705140ab415b828a01041f6815a87e3034c0f043d5926e0ffc0dc817110b60fc4325864d0c9e003c0128039008200f448f86f11296249c1ea89f1127a069c4a8844708a221ea4f8c06913de13dc29c853d02c605f40ea81ff03b6250a4f7c5030ab201dc06f826293db13ec2c783c28de3247c0dc8921018a02ac37849eb8b6a14924f4c93103da249a499c17102d224ca4f3c4b509660f4220cc1170045105e20c8417070927962c089e38b6215b24f0c38d02420ec44efc5230b6216024eec29305510bde1d4827705360bdc16749db895627660c2820e93af12c426e49d58a4a16d428c49d3899a107629685890b75082e20e83848413082c1c1820893a3104421049cf81f6045409c49cd823204ca4e5c1d503f527261d08353070e0eca4e3c0f9025127164a8894f088a24fa4e1c3a105ea0d6c1db43af86b60eba4e0c143040605fa4dfc0d303bd) (q (ReplayFast.packedGroup 6 0x14c4093453b8962111a29cc161076913de13a84d089870e1c1a982e904b613d2050c4f70649027e04f80a100450ade15b84c28a6f053c1d8453580e6256a26fc47f09bd14ce10f85848a630cfc162452f85b61342296c2230226117a292c36f024d148e0a08109093e10a425d833d059114861a582d4855301cc154451d88c210aa28bc39101ba11a4192451588ee058a15bc37f056d144e1af847904d6058a288c23f0a1f12c4211450d843e14aa281c49f097514061ff828c85530e5401284a702420dbc154441786da12ea1fbc9eb028208c611883be8597046409c40e184521404070428786c206f423b80d702c6040c12c833f050d0a7e20b82cb053d0cb619683f7097d14062dd8029025913fe079810b024d13f61c683b3021613ee2bf89eb024d13e60a183b289ef278c2c083b289eb0c8c4f185810761138607d802289bf127c26244dd847e0ae226dc4a104460a3a26cc36f05890f661d889e506490f0e1ec83c28837106c0c444d3820e06742c183b689a30a4c16144cf871a115a01ac19f012d00c60188035065513361378162805711c40154415874610520d1c3a10345132e1d089e080db0e1c03641d9875207620dfc3a1037d0e9e0b7893282570e9c09543b787420eda12fc24f04bd0b161d182c4864b0c4c19243b587420ed2262c3a5099904be1d3812e824f0e9c093412d874e04b225ec3a5099d12ee1d284ca895f0e9426942c987460b22161c3a305850b1e1d182c6892b162424a446d8b4e11b224cc5af093112a62ce850e868716a41a140cf8b52033a246c5b1091912162d88484894f16c42b2448f8b6a123a14cc5550531128e2aa855e819716ac06544998b5a128a240c5a509010f0e2c883c286e715ec1b944958af20dca247c57506e512362bb8372868715cc1a142998ac60a62067c515019d121628980ce801313fc004446d89f2002222fc0f902530e9c094445786b60ec61d083b081ab117406a81de82cb0d7c1cc816488ab0e94268415982960562224c3ab13ad05760a2815c82cf051c0b3432b862e0caa197c317065d0a7e12b829e859f0ea4167427d84aa09f20c4c14903110b461d482d0859b0ea416642d387520b4a16ac3a905a9111e1d584e088770eac26c442f875613720f1c14b03c5077e0a581de83b7052c0ed41dd82960772215c14b137d04de1d6813682630eb40984133875a04ca09ac3ad0269108e1d584da88430eac26f42b9894a0ae220ec3ad139d04e61d68138882b049c1b782c4882303dc1d7c35b0742041c0cf83ae84e309c42c5418b81e6062a207c40d09350ff607b806886530e8419440cd82160662016c48309ce0eac258802c812f0e840664095812a025c01143b387420eca1fdc3a701e604a2101c47704050fde25484a707a10fd62d4856087e3067c08043ef8b6a0e942d984cc87db16d42d983e189420e94112847f09990f761c684a10222089c027c04f066e0cd4147432386260c8a152c39505490f6e06b81bd86c206f21ecc0090afa13f21ebc38d021606b61d381ac87ab03cc08243d380ae041a1dfc3a70452271a1dec5570a210eee0ce850c821316d42b3410182120cdc08041bd862e06f20b2c31702c9001e18b800687730e7425d432d890a100c24d432981ee068a193c4ab04760ae61d584e30906136a0dec477037908061ab8200856b13b409f428f874a0a3a152c073024107ae1d0838b093e07aa147c9d30251098e1bb8379041909862da8548848b16d42b8834284630dc4070421f8b3a15a210ec41f00e60ab210dc059020d080e1cd84be8403036c0824199874e08a40cc41f380e6255a0f5c4cd02860eca0f0c0590001076617f82d283af127c0704199893e06644e341bf86b20bcc1d841bd87360cb2066c38d019906be21281b4835b0334079858b025206ae2ab852e82ff05fc3d041a983de26aa0d3c529034b07ec0c0c5a90a9505fe0bf873d106203dc0c08837074a20d40d1c38d06b603340d0c105033f160c0cec5a90a39066e2348068833310740704197895612fa0cac3ad047227320c9c0f70446062a0a7c14f0a49062e1ad83a102260194094418183021e820c1c4af095a0f420c0c0471066084c417417f905e036439e417d862e0e641964169862e0cb20b2c2650651058e18b832882c316242c3415981a6076a032c9d50209018e1d5823f086e137a005c063001601920aac43b087a0f420a9c4e709060eac2378475094a13640a8c42b085e0f42027c3a5009d053e2da857e809f0ecc2bf85b50a4a16cc027406986ae0c4c034414d8aae153a0a1c57f028316d42d9413f873a1302071c119075a273410680fb03bd03861d2847f04521332066c35b0765021e13b828e810316a42b7406d86260d4c19289e5139101a619281050ada16c428d404f82520d0426640478962120c1d584e9005b08c426d402b862e11e420b83d08053162429640258b62148a003c39904ca0caa002c3fd07f60d42001c14707fa038a000c003005624fc0128943005224c409f802d000224dc0c9894d02ee011c29885330b5616bc29e85470a8a013c0ec800702fa0012027c02d005624fc0148931032625340bb80470a6616bc2a285310b5614f40008937000604fc1df817f000b24f40d080e0800300ac49f8029126205a401289430002251c0fa8003027e011c29885ab0a72) (ReplayFast.packedGroup 6 0x15ca3a4c11307f51d1e3ed87e5044a1ff23a2c293093e0fa22b3c10b071a04820fcc3530acd07de0fc834103ed1cf602f8515846614522cbc27505be0b1228ac13b0b2d10c622e81de859b0d841cd851484f310c413c82cc84df0e6414d82f904de0ac22a8c2dd0aa11cee1ac82df076116e61ac83b687d30b8c214817b09760cd419e83b10a660b0a0bdc5b90b76087c0b082c306660ec20bcc35905e20fba0b9c3e903e105b60b6817702e205ec496416d82e605e40b6893482e705cc49743d986a60f62399c073016d05ce0b989a48de70b1c378c36507611bbe1c483b08d9f0e2417683b08c9f223410b88968083085c338403d807a010419545738ae60eca2a3c5470b010db61b682c28c9b04dc1c0834d05a9192e0b1864b02d1034e0b4816301a6192e01f80e48b6b0ddc1bc820e8a3b06140c742eb842e2282169c07305d602ca01dc2d305a20d341c08138800f0d7c0034037806e00ec1954095822a025220cc20f0a3a082204ac09501fb045409b813501fa10622c2c2f30b0916ce1ad83b28b6312e415643c7878e07722d7c2e307dd164609d859084f7046409a41eb868a0d34146414f829e117a04cc27b01320b3a099c47f03d5045608a80fb026516b6234806c81430e1c050419581f606522d5c185032116a607b84a28b4f0a4c16345a584321cea034c0dd00d1168e10b87648b430dfc217459d81ee03cc408459988c2077a270c0fd09c1165e04d813480cb036c1ab810b00c91656116824a8b2703dc07987948b2308cc04d81368b1f08dc211458d886e113a26dc0a30269066e06e819a846311fc26d412f846204ba2c4c425072308d42104069872201a2032c0f900ca117a10ec21d0209161e079806507f5161602c83ae834b12840d242c1858212ba2bec3870649151e25382ac8353151c0f481a88a8f151c4d643ef87de0ec22bdc0f7020915d646c8575105515de45c8229112115d6114890a8a93096c191419b8722066a2a3c1e51369131611689d8834b0694262414d829a16f22a2c47f034b06942db41a385ea0ed209fc13f034615d2140c0d90209068e09f824703460a042a243ef87de15fa2a2c1f108c6151c3a783930e86037c05042818346091c2a38281027d0ee602b810081db0e7415840e981da003c074428185020aec436428181b60e4c0bf828101ee152442b80570202146c0ce89e30b06084c19283b110ce118c17784ab077221a21d2c0a305ed0aee07b828181b60e4c2088068843b06742c189c8834704fc10e82bb0a8a151c2bb81a310e2221c1d2847f01ee036c1c982010626146428d819d048a278c2c1827306460ec412c82d7050221dc144c363081a0a220d1c1a30af1066e07b819a8347036c10c81a301ee215a2bbc88b0432218215dc13f05761512133c26705610aee09f85470576036c2bb89c90b02278c10b851710b2011c43242bb9112011c15d421d827e08742bac87f0e9a21ac07b885d094703640d1400984be128c004421d843a04fc2a383930aea1d3c43680db01ee081423180688aeb0e4c4e4858113c6152c19280db01be1d0a2a5c4ef0823118c0f8424181e6068a10ec241027e1044407813b10fe1bcc3a680970b02129c2bf8141110621ac2a582f5072e011c08c822f110a127c23f84bb084a10a443e80a302720d3416a82910536087443c4411848204fc2ba874f0ea21ccc09d86cf0e8a27242c084a70afe05041c9841105ea011c08c822f0ea6127c23f84bb084a10a43a580a302720d3416a8291053608743a445758a8e04fc2ba88870af3086442f457581b615d42bbc32910e115d604b858113c6145c42b857181b60ca2120c13f0482220c10c885c8a97085c4394241827e151c12085458ea208643a14411842e1d1a1b9c0f301b6068a120c0f301b60dcc02384110482068c436441181e6036c0d1888886e703cc06d8373020a14644f5852d034621d21b9c871042e219a15ec9df012d0aee443821710e90906085819904520f5c44342318a1a0b2209fc2310a8a1f143e187c10e3a151c3db80f704821f2423f82bb0a9604fc3dc82250ae21ed209fc0f709e212ac09f87b50f7a03741778105033e159a15dc47f01ee0e841c38313057a1ee408982230a5a14a44f58029035615fc2dd856705ae12841a18373095e09cc15d8291084a0b343df42bd81ee0e8418984f1008e1f2423f841104520dd43da80dd020a14640ce89eb048a160c09682730ace022415e82d7059e1efa2b9c3f70afd15c606e81d5020a07ec13085188adf095c1c2456d886e10822b4c58b077a02d22b3c3870761159621a82cc829f053c4e4441186ae065c3da84630821158e11a843f084115861a781388abf011c3dc455b8446044c2bf89eb08bd104607980dd020a01a428c836913d60efa118c2310a89013e08982270942013a118c2410f861f0438e89c90afe0e1c11882f5082205fa118c14113d6152c3db82310f91090612082b88aaf08d42114525811e1494163441180ae10443db455586de0ab20c3c187041d154604780b28a9f023c09345458a8e15122a5c6d902761e422a4c0f701e61bbc09d880c8a8f151c3a6835b10fd151e1ab83530e9d151638e87c10f8e1f0c4e485810f6a278c28b454380ae0e1c17a83ae8a83015c208453f80ae0e2c208453d82160efa094c10b025109f613e83508a63))) (q (q (ReplayFast.packedGroup 6 0xa1c044870b0d0a1a040fc84870b160f7c1de82a311a2014c03887df0eda036c243825908c60ac415b40538166132c02a805900a60434087800885471f7c3b6870b04e6235c0fc8581094e0a8c46480db06ae0e4c2aa84b910de14ac4714273850e022405182728ad70bcc177862484e71db446e84630fbe1c2c46982f90ad6133c2c1819d0da6035c13988d102ca2334192c059020109ce3b687df099e162c1de8581094e15fc084807305260c9441986550166096413988cd00a20d7c14546d38eda1f7c17c84cf0b02129c2bf810911a6118c1fa88d1064a195412c88cd06be0cba1fac46302f90c961ca8073106d0ade471846911290a1e38588dd050e0c9446b82a311921f7c3b6838d06b60ec42c1819d045e0b2c077820085471f7c3b680db071a0d6c1d8858107420a8a143c8dd0e160c943ef876d071a0d6c1d88583033a0fd423182b711920f6c4688165119a016414386d287b71f7c3b6838d06b60ec42c080250222085c15283db11c51b4e10b88e2856f08bc15b82ca8c4b23440b288cc856f2374077870b064a1f7c1c682b70ed90c9619282f3119910c60e0882e85531f7c37882cd037a234412c80d705510c9617782f905ee2342151c9e30fbe0c9419184630545046e08d843089eb026c27a459f838e092a1c7c11303590ade3d0884c84d30e041bc830304d201f415942a3804a096408882170242238c03882b109ba234447282a3071d0ac61ce82b684cb0e6413282b0888f08fc051844706fe0e0c16a834d02711556039855509950fc61f883b28b3702a4081456b861a059418744d182960524108412f84ea0b84047812e867b04240a084d1067a12ea2b0c41f1101151e37e86d30e1203dc38984a30dc114c611986248a57046411c89da89b71584223435189061082026c3450007000c0b3804d06a1086e1ae821a83db08cc26d41e7821227ac085853083cb07944bf81e7135507960f681e5130d13ee420821310a112361c38389071a1fba20bc10b09f60ed21f3c7df043222521b2c29305b6107c2a383b486730f9c0ae433385ca15f2037c06f0ac100f61af803c858f04240a082c685930e2417783b48587166c2cf810902c20ed41db836506660b0a15fc339057e1232163c2c9058e0cf420b4131869a04c221dc2e50a4a15fc442856a82570b94441821f0afe04aa205c4b10875065e1cd8477032d07ce06d8586810b02140f9433789d2120c2b141838816101c0c1412b825a04ac19b887a8a4b04244f58524843f14ac379821f06660b222b5c3b5076e0d942b5457d87160ed226cc2e506d313642bf8368899b11e41b084cc890b0d4c2be435586aa1212143c39b050d038e43380e28c67120c31945218a421082378c47702c9143623b81f086d3023c17286f1076e0da41b2833302561434418456b866e15aa442c369076915ae047856b058d220e17284d88b730bcc2dc46f185ca0ed426c857e862b037418a441585ca023c1ac81bf04ea15fc3788109082908ee11d853a90fb15fc1da41c3830a070c0c842b589560ad218dc31d0636077a1b6c455067a0db229fc2e50a7d0d9e17a8540851f0d6c079822908fe15cc1b38369051d05f61b0817c89ef0d6c27b45398a7216ea26cc10913d6023c096812b067e136241ac0f302591016204840507a115be18c856e87530bd41db42f985ea0b9446940c58396031213cc1c90b5509be18b83a905360be413c826e89a70bcc02c84d28a4b023c292833f0591154e4f685528de314ac4f5821f0afe1bc4162426f84de20d243dc369076114c6149808f0a6121de093852506d204242bf84568de714ac4f5821f0afe1bca2b2c2ff0ac914760e1851c871f12841c7487387fe112a00fc0db06490046008801f01c9184e2c383d506d2184a436c2750b7215fc084852e90d31f5406e87fc90cf052c0a4820890c306d402581668ad715ac0d581268c47088c0d6c38b035913de1c58622808703cc07c876e807b09b40188037007a010a16cc2d909ed216e1c583b2906f0b744ee483593ce0e12419c2dd0589114621c8450855f0a4c084848f0672134201cc03907d50016002816685570aac1b282ae89cb1394113822311c113964788229118d130627284c09063023c16243bb877602ca377c2db0ddd0fae1f5815c89831294260482f830a06d22b6c185036510be217856c8c6713ac11a856c8c4b0724125462387aa184e0cf85b28c23095418c8350871f0c4c1c7848c8c0b184430980228c07181430180228a93188c31280228a2f18cc31a802289eb08e413d41af811206ba242c38f0a910f661c6857280d311a4034428181ee0a02070c0f901c10c561c383d8819f0c540674299862a1212128c251053112261ab8516890f0d4c1c384f486db10a41b684bc885f1224243818302a210ba14fc2df04ea0b0a037c38500de0a7a407c119075a12ac1ce8384901b046409846558526165a329c2350571194632b83a78ca2107c32a41758ca61964214865482db128424f869682d705b40b583a7134e05d449c47a180ae0eba076c30501d91aa625584c08d3b0b5c14480ed05d31aa416d82e90d391aa635482df0d3503b6129825701d905ae0b68941135205ac4d7428984a60954144475386c20caa3a7c0dd01b2184a219c0970287050c1f0436786ce0dc40d6442d886610b41e8474b86a6) (ReplayFast.packedGroup 6 0x9de2748350825314dc094427384a6004c010801d003218b4166851684d309a430a839707260842134c38b04d109be39d83b50bc60b5c17182890bd909a61c683870415097e10382df05ae1a7414486a484b3094c35e82cd0d8d093e18382888483128421484bc8423094c108421d885225e2108c6c3059a1aea105c2530026008400e80190c0a0b3430d4001861e0002031c48309ce018a103c67b0d6a081c33385e70d660d4c06e80f70439081e12982cd0d72199c10c860e840311a418a40cf819e094c16640cf86c2033a0f9c35b026506261e3815c822f0d4c1f74003846604ec1d6809b09ea14542c881c703e60df408b8345069e000c1e483f9031206d20f9c13b013613d428a81c7036206dc08b841a83cf071c0a48147013608cc0d841798f9207cc3e181790f6e08940f341798bf617f404d823309ea14542c881c70f6e03f43dc8379068a11fc1f0871d094200dc2dd835b0f82058436783870f7a05e410341f383e6055c10087c4840f09a43dd42018f921edc38e87b5056a1ee40a6c225029907ce3e187c50f7a1ed43e4871d07120d6c0f987bf013a1edc1008221044a09ec3dc42018f6e11fc04e835b029a1ee4406834d03b2109427c8454829b11fc0a683e083e71bbc2bf81410f6e0f840f3c4f50f71055e438888702ae1d420a6c14d031b03dc4e5415781ee055a0c5c141021210a4173836c82af218c25187c6802b0b7400a41378416084209ac45d0855049e00c802101fe1842090c10b06ae07ca08ec35b050104361ad80f581ee0f4a078c39904dd033e1668477073605cc19640cb826e04d41a783830b1d030e0e4859481730074010811d0add026617785408123055c0f840818216161a024c04900bd01f619a810680f3016417080b280d7093c1ef825f0ab215740c6846b0782116c14c80ca80a70e1c1c588b6806b06140e180b90369008e1ce86a8801b036c19140098012035c00687df0eda036c0de88d68013237400487df00462324119823510420f74472400980a6008c464886f039a003400488d707361a0c34382b911ca00d41138821027616441a28036806b008c46480530eda21bc0e68035049604ec0c58820806b13bc006402380a6008c4108027827613d2011c76d04821f7a004c76d0fbe00d43b687df0012160c04b40098eda0d6c3ef838d00a6020419182590012234c013810300a2008c466827705fa0d8c14540238fbe0e343b6835b0646096400680530d061a1c1aa828511a2133c1ce82fb0536160404c82b3004a01c403e80790242159c011811110420c7440788c8804f014c3b680f3104203bc2c8400981861f7c3b682010eda1f7c04b838d06b602041918009004e0fc2004c76d01ea160404084850fbe0e341ad832304b2233406783df00a61a14340806b11a20024181807100ed01ae16d8581004a15fc084876d0fbe0cfc07880f50a5e0b140358090819f1db43ef800d00a60dbc148829311a20e7418182b300e20af408740c38fbe0e343b6835b01020c8c12c848508c600341aa82df11a2133c2c0802501860dbc09080710561030e3b687df05be133c2c080250afe042413a838d06b60204191825d090a0f7c18983a1001a12dc14f8597008a01ac048810d01e2033c247834308b6081c264841307e61264240406b80ce01ac087409186261f7c1c683a100a6029c3b686850d0211b428380c3024e0f0c22c8090824f0e341d084130123123c085809081870d6c1d083f3012203cc1a14045808a03d408140378136025401b8031018502c608c8384803f0e4c00f40538016014c385876d0fbe23741c6835b05e60bbc04b88cd11a216044f1801f11ae1bc400640af8b42148200ac07303ce142c2a8400b80a61f7c3b6870b11ba0e341ad84cf0b02278c00f88d70016234400a889501b2084c4648119045e02bc4668165000e0f9c4718473095610ac10640af899e160c0ce8324815312c42624015801623443b687df11ba133c2c1819d0afe27ac385882101e6042c2a7812711a6022417b821b1199002e3b687df11ba133c2c080250e1601cc05480530eda1f7c46e838d06b6133c2c089e3003e235c005870b055200361f388e280172084150876d0e1623341888059001a002c017800080171db43ef870b119a0164150831100e6002c48f400d8e161f7c15083110eda2374267858b077a233402c82d3001a0224029838d06b616044f1801f11ae1a0c34384e107b6232411782ca801b1c2c3b688cd00b2005400680ad80c20002054c56701b22252029c7df0eda1c2c2318053104203cc08580ad015e016446688dd071a133c2bf858113d60094253854f024e234c04480a905ee043c09088d111ae035c1af8169065e0e6c12c88e309720aaa057c7df015e23441ca80ad00a620843b680f3075e2372057c053104202b405888d70eda03cc2318165119a0d74057810301ae0fd2057c0ad0fbe02bc3b640b18fbe1db407980db06ae040c057c19d0b06133c46e40ad8fbe014c410810b0eda03cc231870b015e02c446b80db06ae040c28c851b13d6009409380ad021d02c6385846304e502be3ef810b0eda03cc05880af024e149c012810f11ae09ce2b588dc821f0e4c06d812080130e4c01289e302420c8c086810f07be0022029c053050e1c2c46e80a305f1014e46e876d04e6235c1ab87df01b6)) (q (ReplayFast.packedGroup 6 0x1fe0f0869e80ef160c0ce816480b3004c010801d003219dc301867d00b2036c493406b80260084073801900c20b9400e806b001619dc301867d00b2036c279892a80d70d6c17282690762160c0ce857f0746004c010801d003203dc03586050c16185c189827501fe091423f861c80d703dc1ad857b01b6086c34f405586b6081c172807704d20ec42c1819d00aa002407b83d30c8501561ad820705ca03b403a807704d20ec42c1819d0b02278c2bf8141079a0f2c0238441045e004c01081e301ce09fc12b8319101e048c150800104a602e40c58429058e0224046808b059603bc0d5861b00fe1afc344898b0206007c08e821d00aa0dc403541ab88520d6c12680130042007400c849f0a0608741f4847d08f6180c2df867d04560a5400f84670aa502e6360861d0ae21a2a03ac0ed0092081c0098021003a0064052826903c604f4073807506c601dc05c85f50c5a036c0d589190906049a05cc35b05ca09a41d8857f13d6094c0098021003a006404780b901e6220c2a7896712ca1094110810b0c0a185c190842912d625b430e848b0a7501d61ad82e5076215fc4f580130042039c09e801900c201d4079854f082a042c30540758c5217d4316805900e903b60248001040e173417280ed0b0606742f08675021a18ea10fc0db0c110876214847f097503b612981f90d220b342be8696815b0004103827f061e178413f85cd05ca004c00c8059015901de180828880eb036c49140498002094c076804901da00042f0820700260f3401083cb0d2a0b8c09780750d1a0c0c30481e301ce1a4406d898d131e13a42204075800203b43048207000203b434a812f05c617841ad85c1014e0a84126801300420e3408281e3058615fc2c080e70d2204244f180db003e003403b83df04ba1a5c2328074825f109421482850d3101d6171829f06de0a5414b84cb00ea12e4282844b080227b203bc0010d2a081c1e683cb073a13bc03b8699088204ba024c0490c9106ae31b8207079a0f2c220821d0c6103b602382070026008400e801904d2087c07682410c3a180c114847f04b2127c0d583ee84b309a43a5820a81db087c1348047040e0f341e58259053209bc34480ed0882099214cc6cb004713bc011426584d20994137c3f7051e15fc137426584a6004c01080090d1210a416684ef0cfa03ac0fa865c84b3087c0858269008e081c1e683cb04ca110412c819900120b8c0e3822d076a15fc2918089036a061432342598216096434583b501f215fc20b89eb0112117c11081c7036a0a1e0c2865884cb094c024865904a6012408581990c8d087e1348047004e081c1d180130042007400c85f50c6e152423f821f04ca18c4279824f060a18a413a835905be1cec48e857f048a03dc2eb42658852140c2dd8161012e175a10fc6370bea081c1298013079a00841e5863504e60b3427780ed088218c431080eb085207d606f899083c7094c009802101ca0e643a941ab86b617520b2c0db0af504be2148990820b025c13740ff8906139c28840b981e6023c172821f10ed01de1d5807680ff035c06d80070d7d01de26e84a50171016e047897480930c1403f807680830c041324001840e010409782e50356029c009801900920184000805b0bc500060208049035604bc05380130032018410382e50002016402b863c80b7176402d8000809306ac2748207008204bc14384830756029c129801304aa00641b1861101de012402f828d05160ffc18680ff084a124c0b281e3020a1b1c33680690d7904161ad82e513860b0c2c1844d033a06ec082863901ba18fa0f1c2990be103fe0108019084208dc07f412f8356010405381ff040e004c1e78021003217ac274812f046e078c02f867f07960064320816700ae24ec4a481f5128901261b18253002609542068049051900063198000825f13a424183ab0b1217ac31780f3022619fc093822306c604bc35042878ca606aa12fc207079a0f2c221842908820c344de41ab840e010412f81ab04d206b41728286853308542ee428784f6085432e41ad8cd6086430a41ab835a06ac1438670831b11fc112818c850f084c30d41ab850e081c020826905ca094c16681ab08ae16044f1802506b60a643008111021e007c06d82a500e2118c158866485330b940098021003a0064109874f053203dc301429988ae160c0ce835b020906ae0098021003a006430282130cd101060d5804104bf1874109867284b30b7c17186a7049e1b22020c25900821802065c13b09d208dc04d80ca80830964329804084b3097c01081ff079e078c00980e504b213a42ef85e90baa075406f898684bf008400980e504b21d3c109802103fe0f3c0f184e90026007400c860303aa261a12cc48309d20eac129836106560ddc2c7812684830b7c171860b049e185a118c57f0ddd06ae0d580130042007400c8603042619720d5c287035a06ac11885c504261722118c22508fe0d6c250820704d216bc11884f3048217d409d85308483081c250835b08fe089413485af046203dc1d181110266097c22b857f0b02050425782bf048a0c4c139813b0466246a118c4330c2d06b630a82130cd506ae143811301e608c433f822702260d6c0d683fb13d606ac2bf85bd040e09044e483b704be0962143c5d504261772142c48309d20e4213dc53907c1) (ReplayFast.packedGroup 6 0x84c3b9401590821e8c41c883b0e7e10cc4234013847e10fc05180af088e135426d400b81b60282000c00b00261b1400080470d25004e009800b0359004e0058013042218bc30a85eb024218bc114867e8027002c00086930c2a016436182190cd5002e00580190026009c00080cb0d31004e024800b0032007401a82070002131c16d825300260f3401083cb009a017c0b682cd09de1a4433080150d1a093c30480eb088207d2026c3ad06320f2c21284290d2a08cc0e8809b0b2206dc1a7804c806b002c0138018805b0b1c43e401d8002009c34740198092081c00c801d005a1ab417180350d6201542bf83f70cf101561da838d0c1900d600080470d1d00b6024800b003200740008207005a00d402a805b0ca61a5a02dc41f05b60e241da857f0212120c1d1823509d204bc21189b70b4e127409282ae80ab01240058019008e00b201ac02d040e000434a82db09060eac11d842510da1a8c1b18126805b081c00e802d0d9217b416d838907460d6c07984570afe27ac0a0800904520efc23f812d06d60dc41608244805b0f341e58441003a000402a8699038e08b4016805b083e05d4365803509de092a035c35300c3036c1ea405b840e0b6c1c483b50b02129c14982ad00e2000434c81c302e900b61e683cb0882015410382db04a60954016886d0d961a9c20f836313760b0c4d0844b0182140202ac20705b60e2402a8429005a0ed42bf83f70d1100b610382db04a6095427782c3134626e44de80c1017a0c244b18363054e21cc146401d8002081c1298013079a00841e5862b0c4e18c402384410c6e0154214863504e60b3427785d70bea039c06d89908033002c02482070026008400e8019049e00b4315862906b21bbc2c1819d0a92175c310811d0be900b610380010092002c12782e900b6093c016835900c21a3c3778583033a1784304801f0cc101861ac80610dde15fc08486550112074411681b7079600640b3406186b20182016c69b071200b202dc24f05d2081c212805b0c5621b4314405b849e016c34d835905d20186134860d0bca19941d88583033a007a02dc425049e0ba4103838910da00b62f1866308ae160c0ce860b003f0d6c06c83d4802b0d6416c81090461002e0248001040e007400c8061003e02940058015005a016c212806b0876189a035c425040e0b94035848309ce143c110812b0c5618d42d38533066501ae212820705ca10ec31586350c6e127c02f405b80b618d434b8073039206d40c2865680b7016c03586270c6e120c273840a80d701ac26c407385ca08841b4406b8442072431981b5050e1a6202dc02d05ca127c02d836901c2088432381c5036a061433a405b80b6189a016c2e5011e18ac3138635005a18dc24f805f084a016e30f81c500b5017e1c4829302f60cf425d857f066a0ec202dc1850026008400e8019036a152411084df0b76058419940158016006400e80a500c20004103825304aa016c1858363081a0a340288015011e189c25b82730c560b94009801d010617d40fc858b077a1ccc0dc85ab0c3d005625b82e5002a18ac139838906a617d41d880730b160ef4059401589da094c16684b705ca017c10580150d55017e0fc857f0b1614941de8425016a06e4227405b85ca0a2402d808f027a25a202dc4b704a6004c00e862b04e618a412d80830a6a17d2005c30d00320074052820700c20b9400083cd0796016c02f80470882002c047862b0c6218dc02a863480170b944b889730ca201ac31886c90d8e127c070800a80d711140e0896e80bf1a3c34b86270d2a023c20f897080b70c3400c801d014a081c03082e5000213bc02f805b0c4d017e277830d00320074052820700c20b94023805f011e18c412f863680bf0b944ba401f8092017c00f80590d5e017c00f80590be2081c03082e50712115c2c1819d0d1219c408e861a80b308bc08c805880bf0184000868f0712081c17285e108ae160c0ce801f0d2e094c166869106a619d410f857a803f0004129801304aa006400f830d00d602b4346836300be0a2a035c01f061a081c03082e500d6266425c899d0922266a035c01f061a0e2c103806105ca004c1e6801d0796011c220808300d61ab42f286b108ae10a412f857f058e257c12480ab136501ae172806b0c2e01cc4b0895d049216ac1d3406b871601541b280730c39007e1c580610002007c34785e10cea026431d401f81fe13cc1c5820700c20b94009801d0106007c2f985e50baa127c039810512c215fc185833d081a10940e4844e803f13cc1c582e506b6115c2c084a713c601ac03a84890c02199414980730b62007a03ac0130042007400c86050d5601cc4ac8279027d01ae117825300260f3c01080e503be098c3a94061840e173c1c482db0b86115c2c1819d0b92171408e85ca80b30f3c01084ab03be083202ac3890e89012602a804900b2174401180ec80b3012402c85c701da011c2e985cb03ae16ec014853d0b890166076804904ae0c6440785d10b860d6c42d858113c6172424481e30a8d015602a85d500b2095c18c80ed101e17c410c85dc80b3081c0f185e90026008407385d50092007400c80a50bae04f4047896501be177202ac05506b6081c17282690762160c0ce80130042078c073804900320184076807500d6110c187805901ee01fc03b821b0c15)))) (q (q (ReplayFast.packedGroup 6 0x85c04b857f13d6084c075865301c104a64758213116501de0e78076824f13743cc852d0fb5046e1bf83810989038e3b58047019a1e1a05ac52b10fd008e15080b501c623ac3fb88b30432008c48340e7843222ca071c0e701c60a8405a87f7042e241a073c0e7054202d43c08909029a2352073c2a1116602d605a80e7023504962ad83a882371ca408d87db0f32041401086530ff5046e0828109846e033a082c7290ffa1f6c0a687ce800f13cc0828237000d04163ed835b03fe1ff43a3813281ff03d43d540fd871a068a076c2f504f5038607083dd1029039e07380b481d72364296882a81cf01d403e40e5842622da071c39d098101f603e80e1842622e203ec0d1042601f2068c2130ebd033e2748006819710942b640c985aa0002063c2e3058d030616a834d059502f614780470ff902d605a80bd01821fec3f287db06b6216c2c1819d008e1ff41478799023214542a3810d0f55030605e80b50182236410c8890818b025c2c1819d023a15fc0a0835b08fe0a3c24f8133043a140c40a8221115e109442e80c3814610c2060c0970b06067408e889f017e011c45c40bf812e160c0ce811d113e0a3c40a81190a2a151c086883e817b02d439480bb8f0a08643af40b98a561d3205ac09d004623143f287750b52227a058c13f01c502be04f88db0ffa16a445c401f86b6025c2bf858313d60674056853d003e2242056c81f05022052055c90b0ffa086445c409f8f0e0c9c3ba409d8efa1fbc46788fd013e239c04e84331201027e43c88ab013e02860c2822d0b6a082425584ef097e046c4ed409d813a011c473409f91fe08643f7409d8ca623fc10b87ee80a312c408c83ad047a1444028844881230eb40ef81db06361184058407b80f6072c21c82ff092e114a03dc07b05fe024405f845081230bfc04880bb08a1024604e82ff018900be064802f018d022e24683b280f710e404e82ff05a207641c0813080230744008808b031e13c40f8819100f60faa008c09f03a213c4048801101410296002816a814304fc0bf8993133e05dc4ca409189e20242008c4f10022016a043c0870365027e278849303e1026643a82130f85023e09f824a8117074427881f10292124c2378475011502360a480868117021c227401182960044322408788720004216408190be21943da885907ba202a03fc09f01f901f6219889080df0bd42b489c280c708242cc820e800f120c003842280c3018440482170f1d0186030806300de042c0cc885300eb13a424180070aad01be10b80638f4e1eb4010871a80c31e9410b88488057054c0154051868e01ba015c3630906139c20740078056001c10b80070056086425880510c66228a028c4ad09620ddc24180630cbe19842748051102608dc13b806106c201d2030c06309620144409802b0eae13a444f80e901b625ec09d86f700c206ec41d40618486260a028c02b0962018c450806100a20f5c3ab40518962198432f8377090613a41b08051095a08840aa827680c300ac03184b11142227c4e483530b060674030875680eb0554028c05108f2126a031c007043200ae258802b0e4600ac0038049842a1c7a015c07d000e12c401582150c0d00ae03184e9046a0d44241856300fa001c258802b00921f9406e85ac80c701f400384b100c50126024807c80570d8421e8001090612b41c1837707560554015807502d101f600387d100fa1e4c1ad83830a2a1b6c42d8583033a1e8c08687ca80fb1f4425887cd000e0e3c11187ca80ef13ac2c64063842a1f9a024c215000d00860898622800f08d425280210e5e12c43f58007095a0e0c0ee87e101ee075402480e90ff603744c282230f3a1ec428a80630ffe1b8c2a188028093129425887eb0fc21ec403b80490f3901de0ea80f7044614b44cb8529048606740c089b103f607dc0b7807c8093129430c84e90c360d443d884ad070614543ff86e300b21fc4024815480a30f941f1816280430a1400384a509620084109877880431294258802100a223ba03ac3c506f60ddc3258163002e0344135827c80a3084c0034021800e008421b843f06b6036426b84a50962014410988e911e60b8c0d084ce80a31294258838301de03cc09c8213104d008625284b100a2008403a8437094a12c410988f280eb129425882e3042623a2028c051094a12c4109808906b61c4404e882701e613f2028c43f095a12941bf83770002014416b82f305ca0bbc17a890511ee1adc47d826702a1014625284b10043133c009c2130b06067408e88ca800f12943e980071032008425288970e060e0c3b288bd071a004c45882e50a822112010c4a50706001c28a8818800f08d425287d3096222941bf8007115201443b280f306ba13a444b8223117a008417882df118222c42b2843506961082028c4a5000e22a43e984b1114a1c0c45e80750afe27ac2968896800f129425888a5000e088c44b4007894a1f4c45e84a50cde19c425888a50eca1d24079835b0102048429489eb0042035c45b819d0afe0b5c003835f020e22b402886ef0306021c4584075871a06fa008c01103c901ce3db87c904521e4202fc35d09a5002e1a9800a80b713b406740598712026202ac4f1018500361ab800c809b13bc0cb40498732133201ac35b0c25009e1ad83d480430e34094401d8ece036c3ea40198e4a) (q (ReplayFast.packedGroup 6 0x109407b80010392160c0ce835b09e61bac083805d0df2103422740138432003400880970b060674009857f002a043442381190466004404b857f028200041d6849f08fe12ec2128019014607b4165841d018202bc01d834506920dd41bf829d0536046c26884e1062204fc018851304da00f40f5864b026a101c23880ac8033025c2bf81410b0606740868843093e087441e4015823208cc0048857030a018c20e8089014602ea009c219023208cc00880970afe050400087050e02127c37681850dea018c10e841d01461bea006c011001a004c1ad838d114a230c0728896801b086400c8011012e160c0ce8015021a003200cc0010432085c37b40138022004c04b40118032004411780ce8033004400c804d09de001c02080df082201b2020c019002202843a14019802208bc08c83ad008217bc00c831706c201dc3c58157039e061426285b50412018c20c84b302d2035400b8479000a021a03bc0010daa1e3400880fd0afe05040ab876f045e046403b401980821e343b7847f003200441178119000e03a406f89c900da15fc0a0807b0f1613cc0f7815712fe06142628063093a003c25d8339084a02f203dc76f002208bc08c815700ef06142628063093a107410e80a30efd010610c8019802208bc08c80010da21d9c3b28755093e11fc00c80770ec613cc03d857f028212ec212804080f717742ed857d05920b943ad80f10eb901de24f875500021b44008822f023203f42bf87430282061410e8063010a1d7200cc75508fe127c008822f000e27242bf81410976109400c876309e601060e4844f080600e43a1401988fe127c4e4857f028212ec2128011045e08743a180c30eb9004600c8041002208643bc803f837a0b3423b84ef007d0106008800701be006410c806d0a961de200cc21300231d5c0088019000e000436887570ece1d542508111071a0e841f080e504f616ec198835905ea0bbc24a80770ec61d6c148804080331d5c3aa801106a61d5c1c680e50ecd004626e85a280030424000400d842e2232000c0b50276006400084f5012e160c0ce835b0502004405b4001816a006404b8583033a16044f1857f06b604ec03d800103a200441d082330136079c2c884f5006e03ac04a80ef016e001c183847f0866003444d4019816a04ec03d800103a202fc119809b03ce13d401b8095000e0c1c18280df00ee130c00c40bf816a074409d838d0ece13d40738754816b02d4033c4ef00cd02d609d84f5016902ee44c80bb111d02d605a80970b0606741ad813b016e0a040758433017e228a075c8c3042e229a05fc0970b0606741ad82810afe0504219847f114a140c2128429017e227205bc64f0426086446540b5827613d400181cd016e03ac3c680b50ef503ae1c680e7042608643bc40e788fe04ec0f382330136025416b85dd0eae00dc11284a1022e001a05bc76f0ed208543aa40938b461d5a03bc75904261dc2037c40900ed00de09d82330b2200dc28a4067846604ec2cf404585ea025c2c583bd0b0606742bf814106b60e341d081bb00ae01bc39980b700ce047c081804506760d0424784bb084e10a404982510a11027e25a8186812b027c01780948017002c003400d8626036c00682450506040a070c4a101c1038e1ee80e281cb13e41f040e387b2232a070c2d707dd00de1bc8345006d034606b81bd10d101fe08a807e813f095412b809e819711bc0f8406180c21ec2064c4e5104900fe0ac803f02e605740d440c781ae036c0be8006818b057c06540bf846607b4051864c817b071422740bb8852031a05cc5a50e6902d610a8766801b0e4c006408b838a15b201bc09b011600da057c25504ae0322056c9e7026e0f4201cc185007102ae45d821311d902a627184a50405027e1678000813b084c45f408b828e05240d840858146107203ec3d90ea9016608c823913b1007606f801c80ab050c4e4403990c215b2005c4630015008e0c78039032100861098816803f037c2d64007803e008c39487f706b6001c01081190fb6022c2c1819d00a9008600f87290fee001c010879880ab145407f8546804302f43ed401f800e008400f80550042007c008807d000d007e0108007003e1e0c05c801f0f02008c04e82ed0042001c0ff809f072a1ce41da857f07ee1daa02ac0550a5604fa00fc085000e008400f8119004614ac28a809d00b2151a042c007004202d400f407d827a0152028c19d01e9007e028800700420c9c0ff801f015d014645980d901d220a40038021064e242411688d5045225dc1238988804302ec010890711b216a445b40218046001c1cf802100fa01440ff80e7043202ac05f889080fb001c01081190a2a039c10c8891116a031403e80a9117101f62a38023013a158409f808480a313ac028405990d601640bf4021800e00843c280e30e710086010835b012e160c0ce807d015a0f5c2ba82190aed01f602380068043001c41488d5120e042c0cc80471211001e03e87e5000e1fec01084dd0209008603e80070ff61fdc394835b004602741c487e50f32022c027857f0ffa27ac093400780fa1fdc394835b0fca008c04e80210fb6001c3fc86cf021215fc1f687fc804301f43fb87290fca1e6401087da80fb01f43ba8129012e160c0ce889f023a231203ec0d10252038407284dd00f9039610b80e481c3) (ReplayFast.packedGroup 6 0x1c0e0831f072603a400587770156231c38788a101b206ec1fe805703d207bc492898112fa00cc0c4401d802613bc0e781f1092611d42378023011a113a004c1c10011005e27780388013004c014803b001e00b42778039063e03a401e835700121b6c00e87ca8013037400b83b90a320984020818d001101060dd8982807b1cac36687210e5a0e1c076403b89de200437287e30e6220141b3838700731434003403190021f8c398879f01a2064a00bc0170db900b63f386df0fd21c8c3eb835b021a067c1d440298ca6004a00ec01d07c1009e0a28149031d00963cf8793029a1e5200fc227044a1e5200cc2150fa9004e00780190026004200ec0510b6d0066009800f0fce1f7403a87d1100205343954013801e01d400680130032006e40387e10fa605343974019871608543e5871f0faa0d6c0724017829a1b32009c7230dbe1fac3eb835b021a067c42d4011802223bc10988bc80230864175400f8142004411781850412074c02c84b30b6a046404f85150382046c00f801910ce011c215801310aa243c361878911be1c5402b80f708fe024445e8017001e107406c83b90e7a064404480a30a32147c49280711206098425481bb03fa01e4486817111f210144944013802208bc0c2820900b212cc21585b5023214540e0811b003e0064048801d0026086400b801b001e0654420873d0322020c12380571256008c063401f8032004411787ff0e5606140e085b504121f443ee819b004e1fda00cc011045e04640238001030a070402c85150412018c24e81d3032a10740c882470112028c0388019003e1ec439787e10dc61fcc02b810d05ca0eea00fc01f06b6216c2bf858b04c205041de80250dba1f6417280b300ae1e92012c0f708fe00ea00fc38b0d9a1c9c172802d084a10a401c872d080602f200cc731100e1ecc3f186e50a7e1fd2008c047045a06140e0820903a6004400f8019003a00a441688df00860092014c219102e224c2ce802582160efc114847f034d007e116820903a61e6c3ff8801093e1cac07987dd045211fc0fd854d030200a42db8835035e12ba008c22d030a08242da81c10022009c00f4011845a061410481d3008e00443d9878f0f6200943d24011808e0044403879d0e5e0a3c3f04011845a061410481d30382011c018849f00221c643ca835b0b2611fc42d857f04c2050401dc1fd018a12ea008c38b045a061410481d30b6a009439087cb01e613dc034801101ae001c02b87530dba056c28e4031845a061410485b503821f8c39887d50336001c013c3610046034a012c0f9045215140eb401d8f1208643b04019921e086445f40158f661c6c3c7828f0f49004e37f82190e2900461ad80f304e216ca006c075000b001400688f50432229a006c2170426230a002c00d07ba00143bc835b01c500360008011042e0032002c10b03320f74002400b803e001c00a84ef004a006400f800b09de005405380010026007c193801d000d009606f80a70075007e013800706a600541c683b3004a00c400f80df014e000400984e9007900c60188019002a001c1a9838d1392009402387670ae61d52018c019002a001c1a989c9012600962c1819d0b0200942bf89eb0216036c07984ff0b36043a00cc001000e006439a4015809613bc02080310016001c000838d002a011c1a980448097001c020800b008e00c41a9838d0096086438b85730e19012e00380410016011c0188353071a011638285730de90106003800100621b9c06f82190dd213bc01dc001002500761a980db00fa0072018c0310016001c1a980470076037c00f806d08c60dcc102803d8f1a0f643b7403b8016011c003803100760dcc3b3403b86a60f641b987548063009c277800b038e08b4050808e804f001c1a98001071a0ecc05c8583033a009c40c82811045009e000801f003315c4408401581be004e074813d12f5004641382191025002e03a800a801b0004008400b801a001c009800b1392160c0ce877b003a009a005c0011392160c0ce857f00d6002a009c0011392160c0ce83530e6e204c140881c8023084c40c400d800e00344e483dd0afe084c4f5852d1131003600680010426206a006c00706a600041c6821301ca2042005c9eb0e6e042c1df8768800b0864446400182120004002852b0002001411784ab09de013406580b0800300441ad8001012e160c0ce800b01b2084c140870707722122005c011000a0d6c000838d0026003427880970b0606741c68019002a196c02d800b03e1006641d810d11190036008800102460e341ad8013012e160c0ce800d0222005444c800910721284022401586b6039400c40138e0a1bd407286f6801b1bdc451883b06ce2232002c01106b6000404b8583033a001400680d90502004c1dc884e8027025c2c1819d06b60a04386400d800a00440008703012e160c0ce8897021a2112002c2190026003400880970b06067400a8005113200660868846800b127c0e481190466004404b8583033a15fc0a083ad00320c5c1b08031021a11fc25d842502fe06140458063036a012c07d800480630044119801906c20c5c08c83ad1072215c02c818506ee018c20c875302d2005c00780fb02b6124c39e80a48033025c2c1819d000e036c194810100ae20e200ac0010e0a1bd400880970afe050424f847f0976))) (q (q (ReplayFast.packedGroup 4 0x89423f8012802b0044004800d002a1f8c03387cb001e1f5c3ca801f0e42005c06e8034802b003400480670022003400a801700aa00c200ac00f0f2e1fb41478722802703e40d240118ca600360078011001a00240e68013021204ec00a871f0f9618042ff87d5044a11fc119807f006e026c01787d100a60d6c07040158212085400d4013801a01d400d804900261f4401687dc80270124012838b009e0062006c00f0c12181c3f387eb001207343e687230fae01d43f6828f0f2e08cc09d809b006e025400382d70401002600480131096003400980090f49004e0078009002600cc008400d801e009c006401380121eb401480130012003c36b87a7007203dc02f87a9002a13743d9814d0f4500562fb85f90056005201cc00f0f4e17dc2fc80f70f6201841c585850f5200e43d9822503e500e611b84eb00de10ba013c013039e009c02d800a805b053440040138026002401680330f4900b60098009005a00ce00784ef0a1a002c27d402d8052004c004800f0dae1e9c3d687af06b6270c092857f0f1e050426e83e10f6500a600480130e361d04011c00b003b13bc2864013801e0044007800900250046006801080271e9c3d882150f45002600984ef0a1a001c00e80090016008c109889305761d82011c01d0012004c277850d001e) (ReplayFast.packedGroup 3 0x1e44089814f0152001a007c7c30f6e003c00687c9002605e4008879080271f0c3db87c90716137c2dd81610b661c72007c00d0e3a1f0c3db813b0f220a3c3e4813f008e1ee4054838f02ad003600787c90f8600343c887b700230a3c38e400f866e003a006c7c30db21edc38e800d0f86003c36c82c90b721ef41d287ba801f1b643df87c305ca1f0c3db871d06b60edc006c583033a04340bf40098012003c00680130022005c00e8007002a027410988930ec2089409080670041005603380c90029005e009802300190056463882500ca1dda009c0110012003400a87dd0026019c3cd4013801e1f9c3e881d51002)) (q (ReplayFast.packedGroup 2 0x2c000804d02ae01d400740018006002c03a8005000200fc04040078006002c003885f01be13bc09f80e912f5003e10c8001101621940668856801b055c2bc8003801a003c0018790801f003c09187b700e6088c2af400f801e011c3dc87c30e3a00440ab838f02121e42008c00f008e1ee43e187b709ba) (ReplayFast.packedGroup 0 0x120004006885f0132013400340018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15420 : (runProg 6 (evenMask 217) (s15420,get4 s15420 0) p15420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h92 h96 h112 h118 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15420 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5186 u78 78) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u30 Z1467 30),Z2634,(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R Z294 u78 78),(R Z5495 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1838,(R Z3021 u60 60),(R Z4497 u91 91)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5827,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z2087,Z3339,(R Z4834 u90 90)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z7227,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 Z2326 109),Z3759,(R (R Z5042 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5254 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1572,(R Z2756 u22 22),(R Z4204 u90 90)⟩,⟨⟨(R u87 Z343 87),(R (R Z5603 u90 90) u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1943,(R u45 Z3121 45),(R Z4604 u112 112)⟩,⟨⟨(R Z693 u16 16),Z6742,(R Z693 u16 16),(R Z693 u16 16)⟩,Z2175,Z3439,(R (R (R Z4909 u76 76) u78 78) u91 91)⟩,⟨⟨(R u87 Z1187 87),(R (R Z7392 u16 16) u118 118),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3845,(R (R (R Z5073 u22 22) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5347 u84 84) u90 90) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u92 Z1657 92) 96),Z2834,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z397,(R Z5648 u90 90),Z397,Z397⟩,Z2015,(R (R Z3208 u94 94) u118 118),Z4692⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6824,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2224 43),Z3521,(R (R (R Z4947 u76 76) u84 84) u112 112)⟩,⟨(R u96 (R u87 Z1229 87) 96),(R u49 Z2503 49),Z3930,(R (R Z5096 u22 22) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5439 u22 22) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1755,(R u113 Z2937 113),(R Z4428 u90 90)⟩,⟨⟨Z484,(R (R Z5701 u91 91) u112 112),Z484,Z484⟩,Z2056,Z3263,(R Z4762 u78 78)⟩,⟨⟨(R Z957 u23 23),(R Z7026 u64 64),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u124 (R u107 Z2271 107) 124),Z3654,(R (R (R Z4986 u76 76) u90 90) u112 112)⟩,⟨(R Z1305 u90 90),(R u49 Z2531 49),(R Z4080 u76 76),(R (R Z5136 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5197 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1513 u94 94),Z2666,(R Z4148 u78 78)⟩,⟨⟨Z300,(R (R Z5502 u22 22) u112 112),Z300,Z300⟩,Z1884,(R u107 Z3042 107),(R Z4508 u91 91)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5856 u112 112),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R Z2096 u112 112),Z3390,(R Z4843 u91 91)⟩,⟨⟨Z1093,(R Z7271 u64 64),Z1093,Z1093⟩,(R u45 Z2331 45),Z3763,(R (R Z5049 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5298 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1591,Z2795,Z4220⟩,⟨⟨Z354,(R Z5623 u90 90),Z354,Z354⟩,Z1965,(R u109 Z3139 109),Z4624⟩,⟨⟨(R Z747 u16 16),Z6759,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2202,Z3463,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨(R u87 Z1191 87),Z7429,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3861,(R (R Z5079 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5352 u84 84) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1671 96),Z2853,(R Z4328 u22 22)⟩,⟨⟨Z404,(R Z5659 u91 91),Z404,Z404⟩,Z2021,Z3222,Z4720⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6862 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2234 107),Z3572,(R (R Z4958 u22 22) u76 76)⟩,⟨(R u96 (R u87 Z1236 87) 96),(R u113 Z2511 113),(R Z4000 u90 90),(R (R Z5101 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5446 u22 22) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1770,Z2965,(R Z4448 u90 90)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z5736,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z2060,(R u124 (R u96 Z3297 96) 124),Z4782⟩,⟨⟨Z990,(R Z7062 u16 16),Z990,Z990⟩,(R u45 Z2301 45),Z3684,(R (R Z4991 u76 76) u91 91)⟩,⟨(R u30 Z1314 30),(R u113 Z2556 113),(R Z4100 u76 76),(R Z5144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5235 u90 90) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1518,(R u49 Z2688 49),(R Z4166 u78 78)⟩,⟨⟨(R Z321 u23 23),(R (R Z5592 u90 90) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1890,(R u124 (R u92 Z3091 92) 124),Z4532⟩,⟨⟨(R u45 Z628 45),Z6005,(R u45 Z628 45),(R u45 Z628 45)⟩,(R Z2101 u112 112),Z3399,Z4857⟩,⟨⟨(R (R Z1145 u94 94) u118 118),(R Z7291 u64 64),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,(R u45 Z2335 45),Z3773,(R (R Z5058 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5315 u22 22) u84 84) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1602 96),Z2819,Z4240⟩,⟨⟨Z366,(R Z5636 u90 90),Z366,Z366⟩,(R Z1990 u118 118),(R u109 Z3147 109),Z4648⟩,⟨⟨Z772,Z6787,Z772,Z772⟩,(R u43 Z2210 43),Z3488,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨(R u87 Z1195 87),Z7635,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R Z2457 u16 16),Z3875,(R (R Z5086 u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5368 u84 84) u112 112),Z141,Z141⟩,(R u49 (R u1 Z1697 1) 49),(R Z2889 u118 118),(R Z4340 u22 22)⟩,⟨⟨(R u65 Z434 65),(R Z5683 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2046,(R Z3236 u64 64),(R (R Z4738 u76 76) u90 90)⟩,⟨⟨(R Z906 u22 22),Z6871,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u107 Z2241 107),Z3601,(R (R Z4964 u22 22) u76 76)⟩,⟨(R u96 Z1247 96),(R u113 Z2521 113),Z4044,(R (R (R Z5122 u78 78) u90 90) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5452 u22 22) u91 91),Z247,Z247⟩,Z1782,(R u124 Z2975 124),(R Z4464 u90 90)⟩,⟨⟨(R u43 Z516 43),(R Z5746 u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,Z2066,(R u96 Z3305 96),(R Z4805 u22 22)⟩,⟨⟨Z996,(R Z7159 u118 118),Z996,Z996⟩,(R u45 Z2311 45),Z3716,(R Z5003 u76 76)⟩,⟨(R u30 Z1326 30),(R u49 Z2579 49),(R Z4116 u76 76),(R Z5170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5245 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u30 Z1538 30),(R u113 Z2719 113),(R Z4182 u78 78)⟩,⟨⟨Z333,(R (R Z5597 u90 90) u91 91),Z333,Z333⟩,Z1913,(R u124 (R u92 Z3098 92) 124),Z4552⟩,⟨⟨(R u109 Z660 109),(R Z6172 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u109 (R u107 Z2139 107) 109),Z3432,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨(R u87 Z1179 87),(R (R Z7384 u16 16) u118 118),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u109 Z2360 109),Z3823,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5340 u84 84) u90 90) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u87 Z1612 87),(R u87 Z2823 87),(R (R Z4264 u84 84) u90 90)⟩,⟨⟨Z381,(R Z5642 u90 90),Z381,Z381⟩,(R Z1995 u118 118),(R u30 Z3176 30),Z4668⟩,⟨⟨Z776,Z6801,Z776,Z776⟩,(R u43 Z2216 43),Z3498,(R Z4931 u76 76)⟩,⟨⟨Z1201,(R Z7831 u64 64),Z1201,Z1201⟩,(R u49 Z2490 49),Z3884,(R (R Z5091 u22 22) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5432 u22 22) u90 90),Z159,Z159⟩,Z1731,(R u49 Z2898 49),(R Z4368 u22 22)⟩,⟨⟨Z471,(R Z5696 u91 91),Z471,Z471⟩,Z2050,Z3258,(R (R Z4753 u22 22) u78 78)⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z6931 u16 16) u64 64),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,(R u43 Z2247 43),Z3632,(R (R Z4982 u76 76) u90 90)⟩,⟨Z1279,(R u49 Z2527 49),(R (R Z4060 u76 76) u84 84),(R (R Z5131 u78 78) u91 91)⟩⟩,⟨⟨⟨Z277,(R Z5482 u22 22),Z277,Z277⟩,(R u107 Z1827 107),(R u124 Z2986 124),(R Z4484 u91 91)⟩,⟨⟨(R u43 Z531 43),(R Z5809 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,Z2078,Z3321,(R Z4829 u90 90)⟩,⟨⟨Z1005,(R Z7185 u16 16),Z1005,Z1005⟩,(R u109 Z2317 109),Z3739,(R Z5010 u76 76)⟩,⟨(R Z1382 u28 28),(R u113 Z2614 113),(R (R Z4128 u78 78) u84 84),(R Z5179 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5188 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u30 Z1468 30),(R u124 Z2659 124),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨(R Z295 u78 78),(R Z5497 u22 22),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1841,(R u124 (R u107 Z3031 107) 124),(R Z4498 u91 91)⟩,⟨⟨(R Z587 u16 16),(R Z5845 u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2088,Z3372,(R Z4836 u90 90)⟩,⟨⟨(R Z1067 u22 22),(R Z7237 u64 64),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u109 Z2327 109),Z3760,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5256 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1584,(R Z2759 u22 22),(R Z4206 u91 91)⟩,⟨⟨(R u87 Z346 87),(R Z5604 u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1950,Z3127,Z4608⟩,⟨⟨Z724,(R Z6748 u16 16),Z724,Z724⟩,Z2177,Z3452,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R u87 Z1188 87),(R (R Z7396 u16 16) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3847,(R (R (R Z5075 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z5348 u84 84) u90 90),Z87,Z87⟩,(R u96 (R u92 Z1668 92) 96),Z2840,(R Z4300 u84 84)⟩,⟨⟨Z400,(R Z5652 u90 90),Z400,Z400⟩,Z2017,(R (R Z3209 u94 94) u118 118),(R Z4704 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6833,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2225 43),Z3525,(R (R (R Z4953 u22 22) u76 76) u90 90)⟩,⟨(R u87 Z1230 87),(R u49 Z2505 49),(R Z3976 u76 76),(R (R (R Z5097 u22 22) u78 78) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5441 u22 22) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1756,Z2946,(R Z4436 u90 90)⟩,⟨⟨Z485,(R Z5703 u91 91),Z485,Z485⟩,Z2057,(R u124 Z3291 124),(R Z4766 u78 78)⟩,⟨⟨(R Z958 u23 23),(R Z7035 u64 64),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u124 (R u107 Z2276 107) 124),Z3670,(R (R Z4987 u76 76) u90 90)⟩,⟨(R Z1306 u91 91),(R u113 Z2550 113),(R Z4088 u76 76),(R (R Z5137 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5209 u22 22) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1514 u94 94),(R u124 Z2668 124),(R Z4156 u78 78)⟩,⟨⟨Z304,(R Z5504 u22 22),Z304,Z304⟩,Z1885,(R u124 Z3079 124),(R Z4512 u91 91)⟩,⟨⟨(R u45 Z622 45),Z5862,(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z2097 u112 112),Z3392,(R Z4845 u91 91)⟩,⟨⟨Z1122,Z7275,Z1122,Z1122⟩,(R u45 Z2332 45),Z3764,(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5301,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1593 u23 23) u32 32),Z2815,Z4224⟩,⟨⟨Z356,(R Z5626 u90 90),Z356,Z356⟩,Z1966,(R u109 Z3141 109),Z4628⟩,⟨⟨(R Z748 u16 16),(R Z6763 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2203,Z3464,(R (R (R Z4916 u76 76) u78 78) u112 112)⟩,⟨⟨(R u87 Z1192 87),(R Z7443 u64 64),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3866,(R (R Z5082 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5358 u84 84) u91 91) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 (R Z1675 u94 94) 96),(R Z2861 u64 64),(R Z4337 u22 22)⟩,⟨⟨(R u1 Z408 1),(R Z5661 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2038,(R Z3232 u64 64),Z4732⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6863,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2238 107),Z3575,(R (R Z4959 u22 22) u76 76)⟩,⟨(R u87 Z1237 87),(R u113 Z2513 113),(R Z4004 u91 91),(R (R (R Z5115 u78 78) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z5448 u22 22) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1771,(R Z2968 u60 60),(R (R Z4452 u90 90) u112 112)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5738 u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z2062,(R u96 Z3299 96),(R (R Z4786 u84 84) u90 90)⟩,⟨⟨Z992,(R Z7066 u16 16),Z992,Z992⟩,(R u45 Z2308 45),Z3688,(R (R Z4996 u76 76) u91 91)⟩,⟨Z1316,(R u113 Z2557 113),(R (R Z4104 u76 76) u112 112),(R Z5146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5236 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1525 30),(R u49 Z2692 49),(R Z4168 u78 78)⟩,⟨⟨(R Z326 u23 23),(R (R (R Z5593 u90 90) u91 91) u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,(R u45 Z1892 45),(R u124 (R u92 Z3093 92) 124),(R Z4536 u112 112)⟩,⟨⟨(R u45 Z634 45),Z6006,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u45 (R u43 Z2103 43) 45),Z3403,(R Z4889 u112 112)⟩,⟨⟨(R u87 Z1175 87),(R (R Z7306 u16 16) u64 64),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 Z2336 45),Z3810,(R (R Z5060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5316 u22 22) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 (R u87 Z1606 87) 96),(R u87 Z2820 87),Z4246⟩,⟨⟨(R Z375 u16 16),(R (R Z5638 u90 90) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1991,(R u109 Z3150 109),Z4652⟩,⟨⟨Z773,Z6788,Z773,Z773⟩,(R u43 Z2212 43),Z3489,(R (R Z4922 u22 22) u76 76)⟩,⟨⟨(R u87 Z1196 87),Z7675,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R (R Z2458 u16 16) u64 64),Z3880,(R (R Z5087 u78 78) u84 84)⟩⟩,⟨⟨⟨Z146,(R Z5372 u84 84),Z146,Z146⟩,(R u113 (R u65 Z1714 65) 113),(R Z2890 u118 118),(R Z4344 u22 22)⟩,⟨⟨(R u65 Z440 65),(R Z5689 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2047,Z3237,(R Z4745 u76 76)⟩,⟨⟨Z907,Z6872,Z907,Z907⟩,(R u43 Z2243 43),Z3609,(R (R Z4965 u22 22) u76 76)⟩,⟨Z1254,Z2522,Z4048,(R (R Z5125 u78 78) u90 90)⟩⟩,⟨⟨⟨Z262,(R Z5458 u22 22),Z262,Z262⟩,Z1784,Z2978,(R Z4468 u90 90)⟩,⟨⟨(R u43 Z519 43),Z5748,(R u43 Z519 43),(R u43 Z519 43)⟩,Z2067,(R u124 (R u96 Z3308 96) 124),(R Z4807 u22 22)⟩,⟨⟨Z999,Z7160,Z999,Z999⟩,(R u45 Z2312 45),Z3719,(R Z5004 u76 76)⟩,⟨Z1327,(R u49 Z2586 49),(R Z4120 u76 76),(R Z5176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5246 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R u30 (R Z1540 u22 22) 30) u32 32),(R u113 Z2720 113),(R Z4184 u78 78)⟩,⟨⟨(R u87 Z334 87),(R Z5599 u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u109 Z1918 109),(R u124 Z3099 124),Z4592⟩,⟨⟨(R u109 Z663 109),(R Z6261 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u109 (R u107 Z2140 107) 109),Z3433,(R (R (R Z4905 u76 76) u78 78) u84 84)⟩,⟨⟨(R u87 Z1182 87),(R Z7386 u16 16),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u109 Z2361 109),Z3826,(R (R Z5068 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5341 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u87 Z1613 87),(R u87 Z2828 87),(R Z4272 u84 84)⟩,⟨⟨Z393,(R (R Z5643 u90 90) u112 112),Z393,Z393⟩,Z1997,(R Z3205 u118 118),(R Z4676 u112 112)⟩,⟨⟨(R u96 Z811 96),(R Z6805 u64 64),(R u96 Z811 96),(R u96 Z811 96)⟩,(R u43 Z2218 43),Z3500,(R Z4935 u76 76)⟩,⟨⟨Z1220,(R Z7837 u118 118),Z1220,Z1220⟩,(R u49 Z2491 49),Z3885,(R (R Z5093 u22 22) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5435 u22 22) u90 90),Z160,Z160⟩,Z1742,(R u49 Z2902 49),(R (R Z4422 u90 90) u91 91)⟩,⟨⟨Z472,(R Z5697 u91 91),Z472,Z472⟩,Z2051,Z3260,(R (R Z4755 u78 78) u90 90)⟩,⟨⟨(R Z932 u84 84),Z7016,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u43 Z2249 43),Z3635,(R (R Z4983 u76 76) u90 90)⟩,⟨(R (R Z1301 u90 90) u91 91),(R u49 Z2528 49),(R (R Z4070 u76 76) u90 90),(R (R Z5132 u78 78) u91 91)⟩⟩,⟨⟨⟨Z285,(R Z5484 u22 22),Z285,Z285⟩,(R u107 Z1828 107),(R u43 Z3011 43),(R Z4488 u91 91)⟩,⟨⟨(R u107 Z551 107),Z5821,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2079,Z3322,(R Z4831 u90 90)⟩,⟨⟨Z1008,(R (R Z7187 u16 16) u64 64),Z1008,Z1008⟩,(R u109 Z2323 109),Z3741,(R Z5011 u76 76)⟩,⟨(R Z1383 u28 28),(R u113 Z2616 113),(R (R Z4130 u22 22) u78 78),(R Z5181 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5189 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u30 Z1471 30),Z2660,(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R Z297 u78 78),(R Z5498 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1850,(R u124 (R u107 Z3033 107) 124),(R Z4499 u91 91)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5848,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z2091,Z3375,(R Z4837 u90 90)⟩,⟨⟨(R u87 Z1070 87),Z7240,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u109 Z2328 109),Z3761,(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5263 u112 112),Z35,Z35⟩,Z1585,Z2787,(R Z4208 u91 91)⟩,⟨⟨Z348,(R Z5606 u90 90),Z348,Z348⟩,Z1961,(R u109 Z3134 109),Z4616⟩,⟨⟨Z738,Z6752,Z738,Z738⟩,Z2178,Z3460,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨(R u87 Z1189 87),Z7399,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3852,(R (R (R Z5076 u78 78) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5350 u84 84) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 (R u92 Z1669 92) 96),Z2844,(R (R Z4318 u22 22) u90 90)⟩,⟨⟨Z402,(R Z5657 u91 91),Z402,Z402⟩,Z2018,(R (R Z3210 u94 94) u118 118),(R Z4708 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6838 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2230 107),Z3546,(R (R (R Z4954 u22 22) u76 76) u91 91)⟩,⟨(R u87 Z1231 87),(R u113 Z2506 113),(R Z3980 u78 78),(R (R Z5098 u22 22) u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5442 u22 22) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1768,Z2952,(R Z4440 u90 90)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5704 u91 91),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z2058,(R u96 Z3294 96),(R Z4767 u78 78)⟩,⟨⟨(R Z959 u23 23),(R Z7037 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u45 Z2299 45),Z3672,(R (R Z4989 u76 76) u90 90)⟩,⟨(R u30 Z1312 30),(R u113 Z2551 113),(R Z4092 u76 76),(R Z5142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5210 u22 22) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1515 u94 94),(R u124 Z2671 124),(R Z4160 u78 78)⟩,⟨⟨Z307,(R (R Z5587 u90 90) u91 91),Z307,Z307⟩,Z1887,(R u124 Z3083 124),Z4520⟩,⟨⟨(R u45 Z625 45),(R Z5864 u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,(R Z2099 u112 112),Z3394,(R Z4847 u91 91)⟩,⟨⟨Z1133,Z7280,Z1133,Z1133⟩,(R u45 Z2333 45),Z3765,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5305 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 (R u87 Z1600 87) 96),(R u87 Z2817 87),Z4232⟩,⟨⟨Z357,(R Z5630 u90 90),Z357,Z357⟩,Z1967,(R u109 Z3143 109),Z4636⟩,⟨⟨(R Z749 u16 16),Z6779,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2204,Z3465,(R (R Z4917 u76 76) u78 78)⟩,⟨⟨(R u87 Z1193 87),(R Z7488 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3867,(R (R (R Z5083 u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5359 u84 84) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1678,(R Z2865 u64 64),(R Z4338 u22 22)⟩,⟨⟨(R u1 Z411 1),(R Z5676 u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2043,(R Z3234 u64 64),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R Z904 u22 22),Z6869,(R Z904 u22 22),(R Z904 u22 22)⟩,(R u107 Z2239 107),Z3578,(R (R Z4960 u22 22) u76 76)⟩,⟨(R u96 Z1241 96),(R u113 Z2516 113),Z4008,(R (R Z5116 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5449 u22 22) u91 91) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1772,Z2971,(R Z4456 u90 90)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5743 u112 112),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,Z2063,(R u124 Z3301 124),(R (R Z4800 u22 22) u90 90)⟩,⟨⟨Z993,(R (R Z7067 u16 16) u64 64),Z993,Z993⟩,(R u45 Z2309 45),Z3708,(R (R Z4998 u76 76) u91 91)⟩,⟨(R u30 Z1324 30),(R u113 Z2558 113),(R Z4108 u76 76),(R Z5147 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5241 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u30 Z1526 30),(R u49 Z2694 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z328,(R (R Z5594 u90 90) u91 91),Z328,Z328⟩,(R u45 Z1904 45),(R u124 Z3095 124),Z4540⟩,⟨⟨(R u109 Z657 109),Z6007,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u45 (R u43 Z2115 43) 45),Z3405,(R Z4896 u112 112)⟩,⟨⟨(R u87 Z1176 87),(R (R Z7342 u16 16) u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u45 Z2338 45),Z3813,(R (R Z5061 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5322 u22 22) u84 84) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 (R u87 Z1607 87) 96),Z2821,Z4248⟩,⟨⟨(R Z378 u16 16),(R Z5639 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1992 u118 118),(R u109 Z3151 109),(R Z4656 u112 112)⟩,⟨⟨Z774,Z6794,Z774,Z774⟩,(R u43 Z2213 43),Z3491,(R (R Z4924 u76 76) u90 90)⟩,⟨⟨(R u87 Z1198 87),(R Z7732 u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R (R Z2459 u16 16) u64 64),Z3881,(R (R (R Z5089 u22 22) u78 78) u90 90)⟩⟩,⟨⟨⟨Z152,(R (R Z5410 u84 84) u112 112),Z152,Z152⟩,(R u113 (R u65 Z1720 65) 113),(R Z2892 u118 118),(R Z4356 u22 22)⟩,⟨⟨(R u65 Z446 65),(R (R Z5693 u91 91) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z2048,Z3238,(R Z4749 u76 76)⟩,⟨⟨(R Z908 u22 22),(R Z6873 u64 64),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u43 Z2244 43),Z3613,(R (R (R Z4979 u76 76) u90 90) u91 91)⟩,⟨Z1255,(R u49 Z2525 49),(R (R Z4052 u76 76) u78 78),(R (R Z5126 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5459 u22 22) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u43 Z1789 43),(R u124 Z2983 124),(R Z4472 u91 91)⟩,⟨⟨(R u43 Z521 43),Z5752,(R u43 Z521 43),(R u43 Z521 43)⟩,Z2069,Z3317,(R (R Z4826 u90 90) u91 91)⟩,⟨⟨Z1001,(R Z7162 u64 64),Z1001,Z1001⟩,(R u109 Z2315 109),Z3733,(R Z5006 u76 76)⟩,⟨Z1371,(R u49 Z2588 49),(R Z4124 u78 78),(R Z5177 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5247 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R u30 (R Z1541 u22 22) 30) u32 32),(R u113 Z2726 113),(R Z4188 u78 78)⟩,⟨⟨Z335,(R Z5601 u90 90),Z335,Z335⟩,(R u109 Z1931 109),Z3105,Z4596⟩,⟨⟨(R Z665 u78 78),(R Z6669 u64 64),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u109 (R u107 Z2141 107) 109),Z3434,(R (R (R Z4906 u22 22) u76 76) u78 78)⟩,⟨⟨(R u87 Z1183 87),(R (R Z7387 u16 16) u64 64),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2363 109),Z3830,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5345 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1614,(R u87 Z2831 87),(R Z4280 u84 84)⟩,⟨⟨Z394,(R (R Z5645 u90 90) u112 112),Z394,Z394⟩,Z2003,(R (R Z3206 u94 94) u118 118),Z4680⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),Z6812,(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,(R u43 Z2222 43),Z3517,(R (R (R Z4937 u22 22) u76 76) u84 84)⟩,⟨⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z7841 u64 64),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,(R u49 Z2495 49),Z3886,(R (R Z5094 u22 22) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5437 u22 22) u90 90),Z161,Z161⟩,Z1746,(R u113 Z2928 113),(R (R Z4424 u90 90) u91 91)⟩,⟨⟨Z475,(R (R Z5698 u91 91) u112 112),Z475,Z475⟩,Z2053,Z3261,(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z7023 u118 118),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u43 Z2251 43),Z3637,(R (R Z4984 u76 76) u90 90)⟩,⟨(R (R Z1302 u90 90) u91 91),(R u49 Z2529 49),(R (R Z4072 u76 76) u90 90),(R (R (R Z5133 u78 78) u91 91) u112 112)⟩⟩,⟨⟨⟨Z286,(R Z5488 u22 22),Z286,Z286⟩,Z1833,(R u43 Z3016 43),(R Z4492 u91 91)⟩,⟨⟨(R u107 Z556 107),(R Z5823 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2082,Z3325,(R Z4832 u90 90)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z7190,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u109 Z2324 109),Z3756,(R Z5030 u76 76)⟩,⟨(R Z1384 u28 28),(R u113 Z2617 113),(R (R Z4132 u22 22) u78 78),(R Z5182 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5192 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u30 Z1473 30),(R u124 Z2662 124),(R Z4146 u78 78)⟩,⟨⟨(R Z299 u78 78),(R (R Z5501 u22 22) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1859,(R u107 Z3037 107),(R Z4500 u91 91)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5855 u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2094,Z3385,(R Z4838 u91 91)⟩,⟨⟨(R u87 Z1083 87),(R Z7247 u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u45 Z2330 45),Z3762,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5266,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1588,Z2789,Z4212⟩,⟨⟨Z353,(R Z5607 u90 90),Z353,Z353⟩,Z1962,(R u109 Z3137 109),Z4620⟩,⟨⟨(R Z746 u16 16),Z6758,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2201,Z3462,(R (R Z4914 u76 76) u78 78)⟩,⟨⟨(R u87 Z1190 87),Z7406,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3854,(R (R Z5077 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5351 u84 84) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 (R u92 Z1670 92) 96),Z2847,(R (R Z4324 u22 22) u91 91)⟩,⟨⟨Z403,(R (R Z5658 u91 91) u112 112),Z403,Z403⟩,Z2020,Z3211,Z4716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2233 107),Z3553,(R (R Z4955 u22 22) u76 76)⟩,⟨(R u96 (R u87 Z1235 87) 96),(R u113 Z2508 113),Z3984,(R (R Z5100 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5443 u22 22) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1769,Z2963,(R Z4444 u90 90)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5726,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z2059,(R u124 Z3295 124),(R Z4771 u90 90)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z7061 u16 16),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u45 Z2300 45),Z3680,(R (R Z4990 u76 76) u90 90)⟩,⟨(R u30 Z1313 30),(R u113 Z2552 113),(R Z4096 u76 76),(R (R Z5143 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5216 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1516 u94 94),(R u49 Z2682 49),(R Z4164 u78 78)⟩,⟨⟨Z309,(R (R Z5591 u90 90) u91 91),Z309,Z309⟩,Z1888,(R u124 Z3089 124),Z4524⟩,⟨⟨(R u45 Z627 45),(R Z5868 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,(R Z2100 u112 112),Z3395,(R Z4854 u112 112)⟩,⟨⟨(R (R Z1143 u94 94) u118 118),(R Z7282 u64 64),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R u45 Z2334 45),Z3769,(R (R Z5057 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5314 u22 22) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1601 96),Z2818,(R Z4236 u112 112)⟩,⟨⟨Z360,(R Z5632 u90 90),Z360,Z360⟩,Z1969,(R u109 Z3145 109),Z4644⟩,⟨⟨Z750,Z6781,Z750,Z750⟩,Z2205,Z3467,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨(R u87 Z1194 87),Z7507,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R Z2456 u64 64),Z3868,(R (R Z5084 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5361 u84 84) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u49 (R u1 Z1688 1) 49),(R Z2888 u118 118),(R Z4339 u22 22)⟩,⟨⟨Z429,(R Z5681 u91 91),Z429,Z429⟩,Z2044,(R Z3235 u64 64),(R (R Z4736 u22 22) u76 76)⟩,⟨⟨(R Z905 u22 22),(R Z6870 u118 118),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u107 Z2240 107),Z3579,(R (R (R Z4961 u22 22) u76 76) u112 112)⟩,⟨(R u96 Z1242 96),(R u113 Z2518 113),Z4020,(R (R Z5121 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5450 u22 22) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1774,(R u124 Z2973 124),(R Z4462 u90 90)⟩,⟨⟨Z512,(R Z5745 u112 112),Z512,Z512⟩,Z2064,(R u124 (R u96 Z3303 96) 124),(R (R Z4801 u22 22) u91 91)⟩,⟨⟨Z995,Z7112,Z995,Z995⟩,(R u45 Z2310 45),Z3710,(R (R Z5000 u76 76) u91 91)⟩,⟨(R u30 Z1325 30),(R u49 Z2576 49),(R Z4114 u76 76),(R Z5166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5242 u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 Z1529 30),(R u113 Z2718 113),(R Z4176 u78 78)⟩,⟨⟨Z331,(R (R Z5596 u90 90) u91 91),Z331,Z331⟩,(R u45 Z1905 45),(R u124 (R u92 Z3096 92) 124),Z4548⟩,⟨⟨(R u109 Z659 109),Z6008,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u109 (R u107 Z2129 107) 109),Z3415,Z4903⟩,⟨⟨(R u87 Z1178 87),(R Z7345 u16 16),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 Z2339 45),Z3817,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5326 u22 22) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1608 96),(R u87 Z2822 87),Z4252⟩,⟨⟨(R Z379 u16 16),(R Z5641 u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1994 u118 118),Z3158,Z4666⟩,⟨⟨Z775,Z6800,Z775,Z775⟩,(R u43 Z2214 43),Z3493,(R Z4926 u76 76)⟩,⟨⟨(R u87 Z1199 87),(R (R Z7814 u64 64) u118 118),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R (R Z2460 u16 16) u64 64),Z3883,(R (R (R Z5090 u22 22) u78 78) u91 91)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5431 u22 22) u90 90) u91 91),Z158,Z158⟩,(R u113 (R u65 Z1723 65) 113),Z2893,(R Z4364 u22 22)⟩,⟨⟨Z459,(R Z5694 u91 91),Z459,Z459⟩,Z2049,Z3252,(R (R Z4752 u78 78) u84 84)⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z6928 u16 16) u118 118),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,(R u43 Z2246 43),Z3620,(R (R Z4980 u76 76) u90 90)⟩,⟨Z1275,(R u49 Z2526 49),(R Z4056 u76 76),(R (R Z5127 u78 78) u91 91)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5479 u22 22),(R Z272 u22 22),(R Z272 u22 22)⟩,(R u107 Z1815 107),(R u124 Z2984 124),(R Z4480 u91 91)⟩,⟨⟨(R u43 Z522 43),Z5800,(R u43 Z522 43),(R u43 Z522 43)⟩,Z2076,Z3318,(R Z4827 u90 90)⟩,⟨⟨Z1002,(R Z7180 u16 16),Z1002,Z1002⟩,(R u109 Z2316 109),Z3735,(R (R Z5007 u76 76) u112 112)⟩,⟨(R Z1381 u28 28),(R u113 Z2605 113),(R (R Z4126 u78 78) u84 84),(R (R Z5178 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5252 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u30 (R Z1545 u22 22) 30) u32 32),Z2748,(R Z4196 u22 22)⟩,⟨⟨(R u87 Z340 87),(R Z5602 u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1939,(R u45 Z3108 45),Z4600⟩,⟨⟨(R u30 Z688 30),Z6725,(R u30 Z688 30),(R u30 Z688 30)⟩,Z2155,Z3436,(R (R (R Z4908 u76 76) u78 78) u90 90)⟩,⟨⟨(R u87 Z1185 87),(R (R Z7391 u16 16) u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R (R Z2381 u78 78) u112 112),Z3831,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5346 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u87 Z1618 87),(R u87 Z2833 87),(R Z4292 u84 84)⟩,⟨⟨Z396,(R (R Z5646 u90 90) u112 112),Z396,Z396⟩,Z2008,(R Z3207 u94 94),Z4688⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6823,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2223 43),Z3519,(R (R (R Z4939 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R u49 Z2499 49),(R Z3926 u91 91),(R (R Z5095 u22 22) u78 78)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5438 u22 22) u90 90) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1754,(R u113 Z2934 113),(R Z4426 u90 90)⟩,⟨⟨Z478,(R (R Z5700 u91 91) u112 112),Z478,Z478⟩,Z2054,Z3262,(R Z4757 u78 78)⟩,⟨⟨Z936,Z7024,Z936,Z936⟩,(R u107 Z2270 107),Z3641,(R (R Z4985 u76 76) u90 90)⟩,⟨(R (R Z1304 u90 90) u91 91),(R u49 Z2530 49),(R (R Z4076 u76 76) u91 91),(R (R Z5134 u78 78) u91 91)⟩⟩,⟨⟨⟨Z289,(R (R Z5494 u22 22) u112 112),Z289,Z289⟩,Z1837,(R u43 Z3018 43),(R (R Z4496 u91 91) u112 112)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5826,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z2085,Z3327,(R (R Z4833 u90 90) u112 112)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z7201 u64 64),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u109 Z2325 109),Z3758,(R Z5040 u76 76)⟩,⟨Z1466,Z2628,(R (R Z4138 u78 78) u90 90),(R (R Z5185 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15420 ok15420)
