import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s35662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 15369314469) (lf 927848738507571264) (lf 15369314469) (lf 15369314469)) (node (lf 99135164195684672269221896) (lf 927828391100006430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 747672308961034248) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 3391829) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 6198817656675055681552) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806795) (lf 1135001672419639340) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057873069) (lf 738668408241160206) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544503578662) (lf 756688306724732952) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406036) (lf 139646433230906) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 1153019372282200102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563877001) (lf 86867861331998) (lf 14563877001) (lf 14563877001)) (node (lf 106115691372703) (lf 7600977376260437671960) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 1135039055815114848) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 1044932977064640562) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 1144021520621748288) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560226109437932765320) (lf 7084369471799921393704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642341) (lf 140746615652360) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 783705506442493968) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 900815589428756526) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 747678906030800916) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697059469) (lf 79171279937552) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953510057) (lf 9297933715856727310360) (lf 12953510057) (lf 12953510057)) (node (lf 1827033) (lf 9371864829330008408128) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 129753781469226) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 92365419733032) (lf 1302559) (lf 1302559)) (node (lf 4362592317) (lf 1080947480969609240) (lf 4362592317) (lf 4362592317)) (node (lf 138553297895628) (lf 116008409333780) (lf 138553297895628) (lf 138553297895628)) (node (lf 1139548161054703836) (lf 140753863868476) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 116561319559252) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 918826689403387944) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 7010510422517748121612) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458746027) (lf 900799098364952592) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750363153) (lf 8855301946572114755638) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 7674593222366639472676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704425491) (lf 83566776311832) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550600218) (lf 7822239225953552613400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 1080969471739166784) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 12751192124) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509813785) (lf 878307492130979886) (lf 6509813785) (lf 6509813785)) (node (lf 117111747322053) (lf 9371702681051725103134) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 14161576004) (lf 1925351) (lf 1925351)) (lf 140204310388927))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664843) (lf 5829855753602429288464) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510062301381) (lf 1144008871808286764) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 17181016076) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723245044590043142) (lf 3309941) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16308920467) (lf 7600770210677578252312) (lf 16308920467) (lf 16308920467)) (node (lf 1080978823360086160) (lf 954868679756480570) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9372026984762097385646) (lf 1062939679261163556) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691175943) (lf 107212585041944) (lf 3691175943) (lf 3691175943)) (node (lf 35738356211759) (lf 7379562404179991855128) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007699) (lf 954875277631717452) (lf 1007699) (lf 1007699)) (node (lf 1693419988130267224) (lf 129755526299716) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 352291) (lf 105564055535674) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 1144001175226892318) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 17180549180) (lf 7315693605) (lf 7315693605)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 105564055797824) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1134993975838244894) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 9127297032) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261177481) (lf 3408215) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119232770189) (lf 711647912404434960) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 819750796135940142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091621) (lf 9529950222) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600842271574514024582) (lf 3473791) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292339) (lf 9371702677753190219800) (lf 12819292339) (lf 12819292339)) (node (lf 729159) (lf 7822320312737077985344) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 1044926379994873894) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 483355) (lf 1080971123556745246) (lf 483355) (lf 483355)) (node (lf 140200686117023) (lf 918817894920978456) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1144052852273938528) (lf 6510321741) (lf 6510321741)) (node (lf 14020088509751603462204) (lf 1071961172301299772) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 109964249792584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 92365419659304) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 34637770711055) (lf 79171280125968) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434569) (lf 1080959575597514798) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 127553281785876) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936828446616682632) (lf 1080971122617221136) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1581209) (lf 7084333434206809341976) (lf 1581209) (lf 1581209)) (node (lf 1728711) (lf 927847084408291392) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 855777391849996330) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014031999119) (lf 783720904101576748) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 1080947481506611224) (lf 565315) (lf 565315)) (node (lf 778271) (lf 14966636582) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 1153049061109858372) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 131952334995552) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 92367030583336) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 765688906493804556) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 1080943082923098128) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595533) (lf 900819987475267638) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735727) (lf 8707628904894762926116) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876947) (lf 864780748853870616) (lf 10268876947) (lf 10268876947)) (node (lf 4094124077) (lf 9297978751853001097240) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 7600977402648716738632) (lf 8120967257) (lf 8120967257)) (node (lf 17114783987) (lf 15838576700) (lf 17114783987) (lf 17114783987))) (node (node (lf 204817) (lf 107214061436974) (lf 204817) (lf 204817)) (node (lf 117111478853765) (lf 783713200473751582) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 15839420524) (lf 1990891) (lf 1990891)) (lf 9445881518900173848766))) (node (node (node (lf 79790579942186610048679940) (lf 3457353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 6715299469142098378768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 7822284272944942678060) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 1044912086343712780) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365063) (lf 3424633) (lf 87420906365063) (lf 87420906365063)) (node (lf 2007219) (lf 711652312061558808) (lf 2007219) (lf 2007219)) (node (lf 1745107) (lf 1135012667535654970) (lf 1745107) (lf 1745107)) (node (lf 62129856946257) (lf 7010528451209908797478) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 107212585238552) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956079) (lf 864774697781821464) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827037) (lf 1144026463994642508) (lf 1827037) (lf 1827037)) (node (lf 8523833451) (lf 130855843250256) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 6442926115) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 7822284265248361283614) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 140752455188542) (lf 15906709733) (lf 15906709733)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 1080971125838446656) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455598217) (lf 7084324435803647606824) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 17180983304) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454313395251101828) (lf 3391835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95119165653132) (lf 6420223621556246741008) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644899552838074382) (lf 1144009971319914542) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 855761998687207438) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140973577) (lf 878285499884830736) (lf 1140973577) (lf 1140973577)) (node (lf 12282290327) (lf 7084324427007554584600) (lf 12282290327) (lf 12282290327)) (node (lf 974931) (lf 9298059838636526469184) (lf 974931) (lf 974931)) (node (lf 1153054011731804368) (lf 1153025969352065062) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10671579275) (lf 1135014319085289502) (lf 10671579275) (lf 10671579275)) (node (lf 140200551768223) (lf 8855364980474223640600) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369941) (lf 14161117196) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 1071964470836232252) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 7822284270745919422504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404841) (lf 1153002877862707212) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167521805) (lf 3342691) (lf 5167521805) (lf 5167521805)) (node (lf 11142112669538808283150) (lf 7600923328666862616592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434513) (lf 864791188308705334) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438094895) (lf 1044916484390223892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114358941221000) (lf 756694357796782104) (lf 114358941221000) (lf 114358941221000)) (node (lf 34638710399027) (lf 8855220865286147522584) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 8855392024062220468288) (lf 2023647) (lf 2023647)) (node (lf 16980549875) (lf 1071950177185005610) (lf 16980549875) (lf 16980549875))) (node (node (lf 999903581552427150) (lf 94568939520044) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1663171) (lf 1143997876692516888) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1004407181917274154) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985975) (lf 9003074085033454960744) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 138551552344160) (lf 15637749897) (lf 15637749897)) (node (lf 100344827885064449117683724) (lf 783720897055146028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133265261412394) (lf 9395732492) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 6198817661073102192664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178595473) (lf 1080963973644025910) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 107763145932836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235077) (lf 918841536568459288) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389140541) (lf 918817891968040984) (lf 8389140541) (lf 8389140541)) (node (lf 8120901657) (lf 8855365006862502707272) (lf 8120901657) (lf 8120901657)) (node (lf 16577781943) (lf 107764890763326) (lf 16577781943) (lf 16577781943))) (node (node (lf 794641) (lf 864791194952532022) (lf 794641) (lf 794641)) (node (lf 7822338331541218279556) (lf 819741997492781086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 16376291444) (lf 1597603) (lf 1597603)) (lf 141304358904001))) (node (node (node (lf 79791760605869320014209028) (lf 3391821) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124898341) (lf 7526956208386795044880) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629901) (lf 9298023798844391161900) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 8707718963693170966540) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 2007205) (lf 6420223625954293252120) (lf 2007205) (lf 2007205)) (node (lf 1744981) (lf 1080973869248479290) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 104464745218086) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12282224791) (lf 878297595452440606) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 9371810764144247308312) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810587) (lf 1135020364117311566) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 134155988795496) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348923201055662114) (lf 13087211578) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1646665) (lf 9298023791147809767454) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 630578718649188360) (lf 16443613413) (lf 16443613413)) (lf 3326217)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 107215269593152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035209) (lf 7600842277067709333544) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 936823494652952584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7084324422609508073488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125265038) (lf 864786792409727022) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 8781713106670514438158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 864770297587589136) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 7822194189957278826520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 918839883542921280) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 104465013653546) (lf 16577896691) (lf 16577896691))) (node (node (lf 499733) (lf 900827139132686376) (lf 499733) (lf 499733)) (node (lf 1144019871287591070) (lf 8855392002071987912728) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1024093) (lf 14966439950) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131228) (lf 1071984262045827132) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 1333088032240467976) (lf 112163273244748) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15772278987) (lf 9298023796645367906344) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 7010501415318493364236) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 3391851) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105904807) (lf 864770301345923088) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192781) (lf 7379562420672666271798) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361574202983892762670) (lf 8560226080294565445652) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403094675) (lf 783715955561054232) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 819738698957897752) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023575) (lf 1080969471202164800) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 8560226092389193351210) (lf 16980549845) (lf 16980549845))) (node (node (lf 532511) (lf 1135014320024813612) (lf 532511) (lf 532511)) (node (lf 46734412128261) (lf 7379454321087469649950) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1728572) (lf 1925349) (lf 1925349)) (lf 141304358953151))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 32438747488267) (lf 1135039060579942512) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912724082885) (lf 819749696624312364) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863536651) (lf 3482023) (lf 43433863536651) (lf 43433863536651)) (node (lf 63225878470707) (lf 711652307900809240) (lf 63225878470707) (lf 63225878470707)) (node (lf 132505178546321) (lf 9372080996614564446262) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 130852890460196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 954870333587488792) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1080947480969297944) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311240331416) (lf 1144024264971386952) (lf 119311240331416) (lf 119311240331416)) (node (lf 1693419988264583272) (lf 130854635290686) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6510092313) (lf 954870335600754742) (lf 6510092313) (lf 6510092313)) (node (lf 1630279) (lf 9371765731446508404766) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 104459175182396) (lf 7047258181) (lf 7047258181)) (lf 141304291885248))) (node (node (node (lf 92919001325703) (lf 3440975) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723179) (lf 8855121781696298680336) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854109071898132620) (lf 927836087681400876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630434348) (lf 1153035863212032012) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 7379454317788934766616) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 116554675683386) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 130853024677926) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893641) (lf 864777994370547742) (lf 1677893641) (lf 1677893641)) (node (lf 34638307647519) (lf 900803494800850968) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 1135023662652194900) (lf 2056403) (lf 2056403)) (node (lf 17114816747) (lf 17181802604) (lf 17114816747) (lf 17114816747))) (node (node (lf 11611218085) (lf 900827140743299136) (lf 11611218085) (lf 11611218085)) (node (lf 48933166948361) (lf 900806794946347038) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 666607515668217864) (lf 16443547813) (lf 16443547813)) (lf 3293461))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 90119) (lf 90119)) (node (lf 11611185285) (lf 954868685058244672) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877768) (lf 954849988864278558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 93467615510536) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 3424597) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723149) (lf 6715326490739862650896) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139599) (lf 1144008871808598060) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127639757) (lf 747675607495917582) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503578646) (lf 8855193843688383250456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9002984002601856041108) (lf 1144052852273938490) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419347177) (lf 855775192826740774) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972861642219094152) (lf 89620801650718) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117047) (lf 7822338305145354944536) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 1144046255204073568) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 882809985133166652) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 918844288233209928) (lf 127005338427527) (lf 127005338427527)) (node (lf 8560262138234951729288) (lf 819747497601056808) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738601) (lf 8707745983091911983112) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 7084369458605781860368) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 918829987938271278) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 93468420816916) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 89619862126608) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953510041) (lf 9371720692151699734552) (lf 12953510041) (lf 12953510041)) (node (lf 1777863) (lf 7822347334334842257472) (lf 1777863) (lf 1777863)) (node (lf 68727597867123) (lf 130853293113386) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 4228112399) (lf 107213658783784) (lf 4228112399) (lf 4228112399)) (node (lf 175926223028284) (lf 83570937561112) (lf 175926223028284) (lf 175926223028284)) (node (lf 794719) (lf 14161313828) (lf 794719) (lf 794719)) (node (lf 1153060609204256988) (lf 8560226103384309628990) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 1080980471888609364) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 927833888658145320) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110232232) (lf 8560036924712169029644) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552835717) (lf 3342701) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 9371846788543219826704) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843385361) (lf 864791192066850870) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 93469494558756) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704458261) (lf 83567380480024) (lf 5704458261) (lf 5704458261)) (node (lf 35738222026797) (lf 819738701508034584) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901717) (lf 9298239982621621616704) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 13153894460) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362330129) (lf 918841538044854318) (lf 4362330129) (lf 4362330129)) (node (lf 125907840344261) (lf 7084324430306089467934) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 14161674320) (lf 1990887) (lf 1990887)) (lf 9445881521099734106334))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361732267) (lf 6198790635077291409424) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323589) (lf 7379562415175108132908) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 855760899175579660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 3252619) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089971177395601554) (lf 7822131139562495524888) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080978823225868432) (lf 105559559241786) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9372022478413690945710) (lf 8560226089090658467876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893331) (lf 1080953530968047640) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211743) (lf 7527136356769936703512) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 1080976068271931468) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 17181474884) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 107215269134394) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 7379562407478526738462) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 17181696060) (lf 7852564549) (lf 7852564549)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 105559559266368) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 1144001175227203614) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 114358336749576) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 8855148803294062952464) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 9371765740242601426990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 104463134605326) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 6420241640352802766872) (lf 12282388647) (lf 12282388647)) (node (lf 974937) (lf 900825485033406528) (lf 974937) (lf 974937)) (node (lf 1153054011731837160) (lf 140748628918310) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3959676955) (lf 89620801847326) (lf 3959676955) (lf 3959676955)) (node (lf 105015642808479) (lf 9371864807339775852568) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389402717) (lf 1144052852273938552) (lf 8389402717) (lf 8389402717)) (node (lf 141304224768245) (lf 140750239547452) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1080973874818842696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 1144006672785031208) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 639588116927201292) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61027123585063) (lf 1143993478645497872) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523123217) (lf 95665565466670) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574767) (lf 129752305074196) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936828446616682632) (lf 107212048367632) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1384601) (lf 7527055291976643887128) (lf 1384601) (lf 1384601)) (node (lf 2023635) (lf 9298086860234290741312) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 936842186350624810) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 999886538786652302) (lf 94568939208748) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 9298239960631389061144) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 14161362986) (lf 1827023) (lf 1827023)) (node (lf 14093884496544365527102) (lf 8781695128555888640080) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 11342749833) (lf 131954482479200) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162573) (lf 1134999473396383784) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 7010528436916257636364) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648401546) (lf 3285391) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855780147877691534) (lf 79172891050000) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858316945) (lf 918834385984782390) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191861423) (lf 97867541135396) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117108257235091) (lf 864774695835664408) (lf 117108257235091) (lf 117108257235091)) (node (lf 68723570860077) (lf 9371765728147973521432) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288921) (lf 918844281589432392) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 15972810812) (lf 16577880247) (lf 16577880247))) (node (node (lf 532505) (lf 1080971124630487086) (lf 532505) (lf 532505)) (node (lf 125908377247941) (lf 7084333437505344225310) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 15839518828) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054))) (node (node (node (lf 79791760605864921497911300) (lf 3490121) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 684626312090026000) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 864785692898099244) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 1062926485121630220) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (node (lf 12013838485) (lf 9297870665461944008728) (lf 12013838485) (lf 12013838485)) (node (lf 1728707) (lf 1144019866924613690) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 1153014974235623462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546515) (lf 1134996726496591896) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 8855301930079440338968) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 954876377143345230) (lf 1810643) (lf 1810643)) (node (lf 8523833403) (lf 17181573200) (lf 8523833403) (lf 8523833403))) (node (node (lf 1466531) (lf 10939531322) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 864777996316704798) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 140753327874156) (lf 16443580645) (lf 16443580645)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 105561169854499) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906181) (lf 774711501327269928) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 801715504489578504) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793297612932) (lf 3440987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129753983303844) (lf 7084306408210998558736) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092566125297862) (lf 7527136368864564609070) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 1071934784022216718) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 878288798419763216) (lf 44531361898505) (lf 44531361898505)) (node (lf 16577388711) (lf 7379472332187444281368) (lf 16577388711) (lf 16577388711)) (node (lf 679959) (lf 9371846814931498893376) (lf 679959) (lf 679959)) (node (lf 1153054011597586640) (lf 8560172046994641551398) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 86871821664394) (lf 1144021518340046878) (lf 86871821664394) (lf 86871821664394)) (node (lf 864796144030826654) (lf 9298086838244058185752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 761941) (lf 14966423564) (lf 761941) (lf 761941)) (node (lf 141304224719069) (lf 140750642249788) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 864783493874843688) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 6272631652368769122316) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3020005381) (lf 3211625) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594852390) (lf 7822284257551779889168) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395977) (lf 100062001053750) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834702) (lf 1062930883168141332) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3422724115) (lf 878294296514854936) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 783709906099617816) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 954868682172563520) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 140748897353770) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140077751713934) (lf 107213927219244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 9372080980121890029592) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 14161428530) (lf 876645) (lf 876645)) (node (lf 141304358985967) (lf 1153051262549065832) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 139648916504672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7084333445201925619756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 104463000387596) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603766799) (lf 3408241) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 6346391613663047041048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178579145) (lf 100063611977782) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452463) (lf 114360215797796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441557) (lf 927831143637172248) (lf 14295441557) (lf 14295441557)) (node (lf 8389107757) (lf 927825091356999704) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 954873078608461896) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280365750) (lf 114361960628286) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 794689) (lf 878307492667850806) (lf 794689) (lf 794689)) (node (lf 8412634141899923931268) (lf 7084369466302363254814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 16376389748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224686273))) (node (node (node (lf 84122371432583) (lf 3490125) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 7600743184681767469072) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 9371810775139363586092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 8781505939988143390732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 2007189) (lf 6715371531134182948888) (lf 2007189) (lf 2007189)) (node (lf 64327135043605) (lf 112156629106746) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 114360350015526) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12282159239) (lf 107212987383838) (lf 12282159239) (lf 12282159239)) (node (lf 34638576082975) (lf 7527172385566955733016) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056415) (lf 1144027563506270286) (lf 2056415) (lf 2056415)) (node (lf 16980599027) (lf 17181769832) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274378863047984037892) (lf 138551552344122) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 9371810767442782191646) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1152998479547695112) (lf 15906676933) (lf 15906676933)) (lf 3293455)))) (node (node (node (node (lf 1335435) (lf 3424553) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906121) (lf 783718700582027304) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 1044909887320457224) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 129753983254668) (lf 774698307187736592) (lf 129753983254668) (lf 129753983254668)) (node (lf 8781650092016033906830) (lf 8855301942174068244526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 90169885884436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435957261) (lf 864780748316999696) (lf 5435957261) (lf 5435957261)) (node (lf 1581239) (lf 774702705234247704) (lf 1581239) (lf 1581239)) (node (lf 974871) (lf 8855355995265201438784) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 107763548586026) (lf 16577880243) (lf 16577880243))) (node (node (lf 499725) (lf 918841537642201128) (lf 499725) (lf 499725)) (node (lf 9371810785588483047582) (lf 954846691940007960) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832804045) (lf 78070896099342) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606975724) (lf 140753058463804) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 1333122667058085924) (lf 1144026468625399884) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 13893197963) (lf 9371810772940340330536) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 8707601870102859120652) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835723) (lf 3178861) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 9298023783451228373008) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 7527136373262611120182) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 1153049057888632852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 878297595049787416) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 7084369463003828371480) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798002143725928598) (lf 105561170116672) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 1153049059365027882) (lf 16443547861) (lf 16443547861))) (node (node (lf 794655) (lf 1144008874291871788) (lf 794655) (lf 794655)) (node (lf 97926681079912863791333380) (lf 756691605259616286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 778300) (lf 1990885) (lf 1990885)) (lf 141304358887615))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 58827831894059) (lf 1144046259834699888) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871749) (lf 864785690750566444) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 129751768203276) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863536647) (lf 3506545) (lf 43433863536647) (lf 43433863536647)) (node (lf 11289920815357025861650) (lf 7084261376612771282968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1080978823360118984) (lf 900825483422728250) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017710) (lf 134151425392676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3691192343) (lf 83569326448664) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244527) (lf 83570937249816) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 9372081006510169096264) (lf 761931) (lf 761931)) (node (lf 1693419988264583256) (lf 134153170223166) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6510092305) (lf 100066497658934) (lf 6510092305) (lf 6510092305)) (node (lf 5302198343) (lf 864777994169171998) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 104459980488764) (lf 7047258149) (lf 7047258149)) (lf 141304291786944))) (node (node (node (lf 110511187370119) (lf 3457359) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964941) (lf 684626316250775568) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 954857685445673004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623227781164) (lf 1153049057351761932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 113810124955783) (lf 3441021) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307680295) (lf 7527028270378879615000) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 131948912312378) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 134151559610406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573011789929414664) (lf 878307491057238046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672815) (lf 8855337958876459368472) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728667) (lf 1144030862041153620) (lf 1728667) (lf 1728667)) (node (lf 1144052860663513322) (lf 17181818990) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 95119098552453) (lf 918839888039215168) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 918821191845249054) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845)) (lf 3424537))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 954870336271843392) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527527676485861384) (lf 1080950779504492574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 765686707470549000) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001391241) (lf 3490133) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068316684945203691532) (lf 711647909854298128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806735) (lf 819750793585803310) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1153012773601722382) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7600842271574581174410) (lf 3408255) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11437512784544503480342) (lf 756688308335345688) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 7527172407557188288576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 882796790993616934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 86867861594142) (lf 1269787) (lf 1269787)) (node (lf 106115691307167) (lf 918817893310365720) (lf 106115691307167) (lf 106115691307167)) (node (lf 1810525) (lf 138546787582048) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 936853181466918972) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1089541) (lf 3375405) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 954873085252239432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8560262142083443769480) (lf 9371765736944066543656) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 8560226073697495678984) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 819734303461523472) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 927837187193028654) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007367613317292) (lf 9932603412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114908697043081) (lf 79171280199696) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282306713) (lf 6715398552731947221016) (lf 12282306713) (lf 12282306713)) (node (lf 2023641) (lf 927847082797678656) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 134151828045866) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86441664369572064459407374) (lf 1080971124227833896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17248559295) (lf 1134990677303361560) (lf 17248559295) (lf 17248559295)) (node (lf 778319) (lf 14966620196) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 8560226106682844512324) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766217) (lf 116561319755860) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710733) (lf 954855486422417448) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992018976014504) (lf 1153012773467504652) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774698310208405636) (lf 3162479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105872015) (lf 918813495263854608) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 9298023804341949300790) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 765702100633337892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704425477) (lf 107212584730648) (lf 5704425477) (lf 5704425477)) (node (lf 4362575931) (lf 8855256894083166552088) (lf 4362575931) (lf 4362575931)) (node (lf 5973385241) (lf 1135012667536113728) (lf 5973385241) (lf 5973385241)) (node (lf 7986896951) (lf 13959299132) (lf 7986896951) (lf 7986896951))) (node (node (lf 6509813777) (lf 954870335063883822) (lf 6509813777) (lf 6509813777)) (node (lf 112713432342661) (lf 774706003769131038) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 15570985064) (lf 1892547) (lf 1892547)) (lf 9445881521099733975230))) (node (node (node (lf 40134926016521) (lf 3408201) (lf 40134926016521) (lf 40134926016521)) (node (lf 783720904639398026) (lf 6346364587667236257808) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 7527136367765052981292) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 882782497342455820) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 3375481) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466533) (lf 711652310450946072) (lf 1466533) (lf 1466533)) (node (lf 696403) (lf 1080969471201902650) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 1080971123154092056) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 7600923333064909127704) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 112158239883340) (lf 1007643) (lf 1007643)) (node (lf 8523849851) (lf 127557308317776) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 109964249595962) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 7527136360068471586846) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 1062972120357503038) (lf 7852564517) (lf 7852564517)) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 30239321546759) (lf 107215269396544) (lf 30239321546759) (lf 30239321546759)) (node (lf 128106595147913) (lf 1080950780041494558) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 711647914015047696) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465358) (lf 864786790262194222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 129751902421006) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973581) (lf 3539327) (lf 1140973581) (lf 1140973581)) (node (lf 12819292327) (lf 6715389545532692463640) (lf 12819292327) (lf 12819292327)) (node (lf 729111) (lf 8855337980866691924032) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 8560145025396877279270) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959644179) (lf 107212987891742) (lf 3959644179) (lf 3959644179)) (node (lf 140200551833775) (lf 7822347312344609701912) (lf 140200551833775) (lf 140200551833775)) (node (lf 794717) (lf 14161084424) (lf 794717) (lf 794717)) (node (lf 141304224768237) (lf 936856480001851452) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 109964249989192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181279307) (lf 7379562412976084877352) (lf 7181279307) (lf 7181279307)) (node (lf 108807456308923179341512744) (lf 81373255860236) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 7379562399781945344016) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 1135002771931267118) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 134150351650836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114358941237388) (lf 734173610880778264) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953395353) (lf 7822203197156533583896) (lf 12953395353) (lf 12953395353)) (node (lf 1728663) (lf 9371873836529263165504) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798484) (lf 1044928579018129450) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 999903581552459926) (lf 864785697394393132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 9372026936926361485336) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 14966669354) (lf 2089183) (lf 2089183)) (node (lf 14093884494345342271550) (lf 9003056057440805912656) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 10939727968) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 1144006672785342504) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 8707628891700623392780) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 3309935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 1134986279256850448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595529) (lf 927841585239539766) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 11006345252) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408787) (lf 878307490654584856) (lf 14295408787) (lf 14295408787)) (node (lf 8389107771) (lf 864774695634288664) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 8855355999663247949896) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 16375513148) (lf 17114783975) (lf 17114783975))) (node (node (lf 794649) (lf 107214061633582) (lf 794649) (lf 794649)) (node (lf 117111747289221) (lf 783713203023888414) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 15972810835) (lf 1925283) (lf 1925283)) (lf 141304359002353))) (node (node (node (lf 79791760605869319544422404) (lf 3293515) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053937981793255562) (lf 7084234350616960499728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793800333) (lf 8855301941074556616748) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 140746884087820) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113809185431687) (lf 3473785) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443138213) (lf 9371657641756916432920) (lf 16443138213) (lf 16443138213)) (node (lf 1990867) (lf 927851479636181050) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 97867675353126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 864774699392434200) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810635) (lf 1080977167783559246) (lf 1810635) (lf 1810635)) (node (lf 8255332411) (lf 129757942218856) (lf 8255332411) (lf 8255332411))) (node (node (lf 1351717) (lf 13087014970) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 8855301933377975222302) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 140753864745076) (lf 15638241477) (lf 15638241477)) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 105564055994432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 6715398561528040243240) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 855758700152324104) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793767399558) (lf 3490139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062944631225090188) (lf 756683908678221840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 7600923345159537033262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590605) (lf 140747018305550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435957263) (lf 878297594512916496) (lf 5435957263) (lf 5435957263)) (node (lf 135802505322675) (lf 7527046284777389129752) (lf 135802505322675) (lf 135802505322675)) (node (lf 778263) (lf 7600977398250670227520) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 8560226090190170095654) (lf 1990771) (lf 1990771))) (node (node (lf 499739) (lf 864783498371137576) (lf 499739) (lf 499739)) (node (lf 1144019871287656622) (lf 9371873814539030609944) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8389369933) (lf 140751649472524) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 1044949469739221052) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 112163273048140) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 8855301938875533361192) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 90169349013516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167751181) (lf 3309929) (lf 5167751181) (lf 5167751181)) (node (lf 11142328850567594852366) (lf 864770299735310352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418185) (lf 1135007169977466934) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834670) (lf 1071938082557100052) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422740499) (lf 774708756306296856) (lf 3422740499) (lf 3422740499)) (node (lf 33539064487979) (lf 9297942723055982067736) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 9298113881832055013440) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 8560145027595900534826) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253977) (lf 94568939716652) (lf 253977) (lf 253977)) (node (lf 46734412161093) (lf 756691602709479454) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985919) (lf 1153052362060709992) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 139651063988320) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 783720899605282860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789811215) (lf 3441009) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 6420178589958019465240) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 1135007169977778230) (lf 114912724066449) (lf 114912724066449)) (node (lf 131407143362735) (lf 127554355527716) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14295408773) (lf 927848735823216664) (lf 14295408773) (lf 14295408773)) (node (lf 11658900736126696767532) (lf 954846689523875864) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564368537) (lf 1080973869248675912) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393833) (lf 127556100358206) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 4362280977) (lf 900827140072210486) (lf 4362280977) (lf 4362280977)) (node (lf 8412670170696942895236) (lf 819742000042917918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 2097363) (lf 7315726437) (lf 7315726437)) (lf 141304291885296))) (node (node (node (lf 92918464454791) (lf 3359055) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 7822104113566684741648) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 900814489917128748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 1153029266142167052) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443023509) (lf 756688304174596120) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632900) (lf 113256140750906) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792527921232) (lf 127554489745446) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1253401) (lf 864777994168983582) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 7600959361861928157208) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826971) (lf 1080980466318442580) (lf 1826971) (lf 1826971)) (node (lf 16980599019) (lf 130857722298476) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348921001831055364) (lf 139651063988282) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 900806793335734302) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 78074452492296) (lf 15906676901) (lf 15906676901)) (lf 3424531)))) (node (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 1135014321366990912) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 9371729708147047514152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 1062924286098374664) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 783705503892357136) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 864786794020339758) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 738671706776043540) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435957257) (lf 864770297789153296) (lf 5435957257) (lf 5435957257)) (node (lf 1499305) (lf 8855211858086892765208) (lf 1499305) (lf 1499305)) (node (lf 103367511432038938879508502) (lf 918839885153534016) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 114360618450986) (lf 16846315699) (lf 16846315699))) (node (node (lf 4093812749) (lf 92365419511843) (lf 4093812749) (lf 4093812749)) (node (lf 1144019320927797406) (lf 9298113859841822457880) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16980353237) (lf 14161182740) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975708) (lf 1099008059235991612) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667058085896) (lf 113262784675918) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8634004080183119200394) (lf 900812290893873192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 91268860657676) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971431) (lf 9371810759746200797200) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418129) (lf 7822284278442500816950) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 1153052356423565332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 819744752580083736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 7527091320773662916632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1135012667535917120) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 11945869362) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080579601) (lf 107214061125678) (lf 2080579601) (lf 2080579601)) (node (lf 97926681115941660810297348) (lf 8855193846986918133790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1826876) (lf 1876163) (lf 1876163)) (lf 140204578889919))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 138551552344184) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 112713566560397) (lf 94564442914860) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 130851279847436) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 3178869) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388627) (lf 7379409281792660979736) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 918839882200645690) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8855513644349823500462) (lf 17181212708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691175955) (lf 89620398997528) (lf 3691175955) (lf 3691175955)) (node (lf 35738356244511) (lf 1134990677303050264) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 927853679867445324) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 17181425726) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 303139) (lf 107214598307894) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 86867861520414) (lf 6912811079) (lf 6912811079)) (node (lf 7852630117) (lf 122608297689148) (lf 7852630117) (lf 7852630117)) (lf 141304157569216))) (node (node (node (lf 84122371432581) (lf 3490127) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124849165) (lf 9297843639466133225488) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1080958476085887020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 1153051256375050252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113811198828687) (lf 3506557) (lf 113811198828687) (lf 113811198828687)) (node (lf 30239992635415) (lf 7600815246673852039192) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 8053850170) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 17181229094) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268893321) (lf 900827138461597726) (lf 10268893321) (lf 10268893321)) (node (lf 69823216672799) (lf 900803496411463704) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 9372081013107238862932) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 17181868148) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 918841539252813888) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 918821193455861790) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 738665109706276872) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490073))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 105559559241763) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 86869472444446) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7231889363602151653384) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856059404) (lf 7084261372214724771856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028197556239) (lf 7084369475098456277038) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 765690006005432334) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7600842271574581174406) (lf 3441023) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730988573316399126) (lf 9297915701458217795608) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729171) (lf 7600959383852160712768) (lf 729171) (lf 729171)) (node (lf 141303419347153) (lf 936839987327369254) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 253979) (lf 107212987695134) (lf 253979) (lf 253979)) (node (lf 140200686117039) (lf 8855355973274968883224) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321749) (lf 139646433427552) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050138345532) (lf 1044939574134423612) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 872488965) (lf 3391789) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 109962102308936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262142083443753096) (lf 864783491727310888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 8707908112678497615880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3162467) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 864770297587777552) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 954858784957300782) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 107212048171024) (lf 79724123619464) (lf 79724123619464)) (node (lf 1581225) (lf 783709901938868248) (lf 1581225) (lf 1581225)) (node (lf 1777815) (lf 8855365002464456196160) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 17181261866) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 105014032031887) (lf 107213658980392) (lf 105014032031887) (lf 105014032031887)) (node (lf 17181450430) (lf 1143997876692320280) (lf 17181450430) (lf 17181450430)) (node (lf 1040479) (lf 1004407181514620964) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 1153035866970128452) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 15637749927) (lf 1144030866671910996) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162629) (lf 1080956277062631464) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 93467883945996) (lf 1925227) (lf 1925227))) (node (node (lf 918813498284261508) (lf 3211631) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384938639) (lf 954842292282884112) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858317001) (lf 9371810780636921724982) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 7010528450110397169700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981044251920580612) (lf 864774695634100248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 819738703118647320) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288969) (lf 1144019866925072448) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 15570108476) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092319) (lf 95668451147822) (lf 6510092319) (lf 6510092319)) (node (lf 125908377215173) (lf 6715398556030482104350) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 15571083368) (lf 1892515) (lf 1892515)) (lf 9445881521099197104318))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053937981860438178) (lf 6420151563962208682000) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 121510062301325) (lf 7600923344060025405484) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722712141) (lf 936825693676208140) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 113809185431691) (lf 3408249) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466517) (lf 8855148807692109463576) (lf 1466517) (lf 1466517)) (node (lf 679955) (lf 105561169854522) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 765703200144965670) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 89620399194136) (lf 10268893319) (lf 10268893319)) (node (lf 35738356146207) (lf 7822284261949826400280) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 1135019264605683788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615675) (lf 129756331606096) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 116561319460922) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 7600923336363444011038) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 140751649882174) (lf 6778560549) (lf 6778560549)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1080969474624847936) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 9372080983420424912926) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 9297870661063897497616) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 95663954542638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 17181032462) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 734170311808974864) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577454263) (lf 774702702684110872) (lf 16577454263) (lf 16577454263)) (node (lf 680007) (lf 900825486644019264) (lf 680007) (lf 680007)) (node (lf 1153054011731837136) (lf 8781505954281794551846) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10671579283) (lf 1134996726899245086) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833759) (lf 927825092565123096) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 14966390792) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 1044942872669356092) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1144024269602144328) (lf 1384489) (lf 1384489)) (node (lf 5167996939) (lf 7527136365566029725736) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 8559955859918876213260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3020038157) (lf 3309923) (lf 3020038157) (lf 3020038157)) (node (lf 61027123585039) (lf 7527136352371890192400) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412305) (lf 1144009971320225838) (lf 53331750412305) (lf 53331750412305)) (node (lf 61030076637231) (lf 17181081620) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 114358941237384) (lf 878288798956634136) (lf 114358941237384) (lf 114358941237384)) (node (lf 105565331456152) (lf 783709904489005080) (lf 105565331456152) (lf 105565331456152)) (node (lf 1827015) (lf 954868680561950784) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 1062942977796046890) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459918) (lf 878307491996762156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 1134990677303558168) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 93464058888234) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 1153052360450097232) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 13087211616) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 9372080988917983051816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 97865930522636) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 1143993478645809168) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858284177) (lf 954863183003811894) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485231) (lf 104464611000356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 10268876933) (lf 10268876933)) (node (lf 4362575917) (lf 900803493190123544) (lf 4362575917) (lf 4362575917)) (node (lf 5973286937) (lf 927851480844189768) (lf 5973286937) (lf 5973286937)) (node (lf 17114783927) (lf 2097212) (lf 17114783927) (lf 17114783927))) (node (node (lf 532497) (lf 107214597996598) (lf 532497) (lf 532497)) (node (lf 8412670172896167502018) (lf 9371729702649489375262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 15973736558) (lf 1990851) (lf 1990851)) (lf 141304359002305))) (node (node (node (lf 79791760605869320014209030) (lf 3375437) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 7379382255796850196496) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 864785694508711980) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 8560145011103226118156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (node (lf 1351829) (lf 6346436649659320827928) (lf 1351829) (lf 1351829)) (node (lf 1728659) (lf 109957605818426) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 11140562982) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 1144021517937393688) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 9298023787849274884120) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056413) (lf 113257751511118) (lf 2056413) (lf 2056413)) (node (lf 8255266875) (lf 130857453863016) (lf 8255266875) (lf 8255266875))) (node (node (lf 10773096719422698307588) (lf 131954482479162) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 864777997927317534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 76974940848136) (lf 15638241445) (lf 15638241445)) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 105561169879104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 783718698031890472) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 882780298319200264) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399556) (lf 3539291) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129753983303820) (lf 9371702673355143708688) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092566125297806) (lf 7822284274044454305838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590573) (lf 8560226076996030562318) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957193) (lf 107212047859728) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 7600833261072361553944) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 7822338327135587500096) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 11408998442) (lf 7852679219) (lf 7852679219))) (node (node (lf 172045) (lf 878307491728326696) (lf 172045) (lf 172045)) (node (lf 1144019871287656606) (lf 954846690329395224) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 761933) (lf 14161133582) (lf 761933) (lf 761933)) (node (lf 139104664527069) (lf 140751447654460) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 1080976073842098252) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 864783495485456424) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 738667308729532428) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 3342697) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388905489) (lf 1144014369366425654) (lf 44535388905489) (lf 44535388905489)) (node (lf 110620845065368920025317422) (lf 140747420958740) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 82814444134824463330082835) (lf 878296495538143256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576115755) (lf 9371729699350954491928) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 9371900858127027437632) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 1153025969620500522) (lf 16980549861) (lf 16980549861))) (node (node (lf 253969) (lf 107213927415852) (lf 253969) (lf 253969)) (node (lf 55531042086981) (lf 7084306415907579953182) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 679996) (lf 1892581) (lf 1892581)) (lf 141304358953199))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 32438747504683) (lf 131954482544752) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114897932) (lf 7084369473998944649260) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 114358605185036) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863553039) (lf 3457393) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284424723) (lf 6715326495137909162008) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178579089) (lf 1144014369366736950) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773255855) (lf 129753378816036) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954846693886673028) (lf 954852741401444376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 83569326637080) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1135017065582428232) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 129755123646526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509764625) (lf 918841538581725238) (lf 6509764625) (lf 6509764625)) (node (lf 8412670172895966150788) (lf 9297978755151535980574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 2097375) (lf 7852597349) (lf 7852597349)) (lf 1157564759124345024))) (node (node (node (lf 110510650499207) (lf 3408207) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898317) (lf 684626314640162832) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707800064226900869260) (lf 918828888426643500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 8560226075896518934540) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 3391869) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152365310100) (lf 7084306412609045069848) (lf 134152365310100) (lf 134152365310100)) (node (lf 102762089264516544363790356) (lf 1080977167783411770) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 129753513033766) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 864780749256523806) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705567) (lf 7822320290746845429784) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 116556286394452) (lf 1728715) (lf 1728715)) (node (lf 17114816755) (lf 134156257230956) (lf 17114816755) (lf 17114816755))) (node (node (lf 10773348923200854310916) (lf 900825489529700416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 8855337962174994251806) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 639585917903945736) (lf 16443547845) (lf 16443547845)) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 127004935774343) (lf 1144019869408149568) (lf 127004935774343) (lf 127004935774343)) (node (lf 7969930299079227113608) (lf 819747495050919976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500754985) (lf 1071931485487333384) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743847) (lf 7084333429808762830864) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523156041) (lf 9371810776238875213870) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 91269397528596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79724190736521) (lf 878307490117713936) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499289) (lf 774702706844860440) (lf 1499289) (lf 1499289)) (node (lf 1777875) (lf 9298077853035035983936) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 127554758180906) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998019837231116) (lf 92369916264488) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1581121) (lf 9371900836136794882072) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 14966489108) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606910172) (lf 140753461166140) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 116559172075604) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 9371846801737359360040) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 747674507984289804) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105904783) (lf 900799096754339856) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 864791190456238134) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 91270471270436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 878301993096364056) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 7600878297068635340824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 1144019866924875840) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 127555295051826) (lf 2023543) (lf 2023543))) (node (node (lf 4362330137) (lf 864786796906020910) (lf 4362330137) (lf 4362330137)) (node (lf 97926681115943859833552900) (lf 756691606870229022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 14966833214) (lf 1876131) (lf 1876131)) (lf 140204578824383))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 139651063988344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1080958476085575724) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 134149814779916) (lf 16846250155) (lf 16846250155))) (node (node (lf 81605370723245044590043146) (lf 3277173) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16308953267) (lf 7526983234382605828120) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360118928) (lf 927847081589604410) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762365821102) (lf 855774093315112996) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3691241495) (lf 83569326710808) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 1143997876692008984) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 8855365009061525962828) (lf 680011) (lf 680011)) (node (lf 1693419988264484952) (lf 127556503011396) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 319523) (lf 107214598504502) (lf 319523) (lf 319523)) (node (lf 4899528711) (lf 1134993975837933598) (lf 4899528711) (lf 4899528711)) (node (lf 7315693637) (lf 129749620514876) (lf 7315693637) (lf 7315693637)) (lf 3162371))) (node (node (node (lf 92918464454789) (lf 3375445) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477723173) (lf 9371630615761105649680) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 94566053838892) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 1153052355886694412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579116744491030) (lf 7822176175558769311768) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8117540287063797563540) (lf 138546787385402) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 7010564480006927826982) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268876937) (lf 918841536971112478) (lf 10268876937) (lf 10268876937)) (node (lf 69823216607263) (lf 9371846792941266337816) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 131949449314400) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 855781789896507442) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11342749829) (lf 927847087293972544) (lf 11342749829) (lf 11342749829)) (node (lf 99135754527527676485877828) (lf 9371864810638310735902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p35662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x319c48084a11206226c2d851018c4e3dca87fc3b51f5143f61ed8402a1f71bd447488eb11a943e61da83fe8fcb12e425f84ad18ca318c7e58c66800b001444c87e4a1231ce4848509b89d2167484d50f7810e43d626c812ea1e70f9483c50f18aae021c098812f013a033401e8039083e43be29b8182a1db229444250eb920621d2874c0310189413e0f4904ea1cf0dec86750e18b5a4382872c8351099438e286850b0609419e27490668fdb13a43f650d383a6434a870c7cd0d921f1a46bc8d911ad437e0e88a98a1bb189c3af44fd878e13f2417c4e90b3a1ce441750db83a62f1286cc5c50045435e1058ef0a1ab074c63f50d383962c6a848c4e90b3a4242868c59f0f3d433e1058304a19b13347e450cb856e2424416c8d910592c460e68b10a19313a484850c78eb642de85b88f6a18b15442cc84e502861ca427c90c3a1561d6a858c4e5028642c20a6c155029a008a860c625080542fe2ce87a0a17b10cc2c150bb8d921f7285cc14f004542b62c890aca16f23e447350b59002229447e50ad8eca1d0427285430e5242b2841d0830ead42563a785ad0f9e4252859c4e521631ca427c50af8aaa41aa82ac5710ad24152856c4f91102221447c88a511ce241447e87570f4e1b9c3c050ab9fa6239a854c07d00e6008a81dc7412075429e18190a5867e20dc851c8f91081428627283b509e941163b29044906b240c41a46cf8d9e427284fd04b11c9221e48188870a3942763a4874d0ba5426e2aa850090ab215c42a5099921221ee46c887aa12f1a3c26b8478a12b1dc43e250938e7216743ce4c138a8630462cc84e50e521e140cc84f8826b0c04182813505b52bbe6088c13039a0ca45774c119822074c609509182a61402847c54d211b18943af508b8a8e12fc2d8508981e23f2a843cfb9004542162688498a107145c201508181e63f2a83fc149004541f62c0879c907323ac41c47fb91d61fea83dc90320f540c68188900a0f721341d150798d8e124a83bc5ad07121f142c081aca0eb1de43bb85d2a0e70064066507189da1ddc38f506f854e3d2a836c0f1092941ae274859b0a0141a62748500a0cf0f0427e50658bd21a72831c4e909f9418645288a2a0bf16b41c886c90f91025e0b783e90a75025604a8007012d417636786d30ba5416e3b383470f09416635d86c10ba5415e2d7838120ab05c40d650538322038c0d5483d90ae20f2828d0371101413e32c8268a09b226c825c903120141262cf868f0f3d411e2d3874706ca1ea2822c5a70e8e0df43d4504387ca1092820c8f911ed1016202903f910240f647c8864910723ac441503b8b4e1d9481787a9207323dc81bc8f9120940d630387c29f9f3f3c47b4807914a201a3ffc8f90ffd40ce45188a511dd40c6481884ca05f1d943c24813832206b23f6c59b078213fa352c0a1057a1a9230bc06b102623c43f646158c2e185429d502d8e9e1f127fcc1e70c2e3fe2815c5cd0b820144114501b83d2406a814c0390199409e13185d28ffb22943fe502581420312811c0391f720312810c60d1ff5407e2f5863e880f17b42038640a03b232435a501b8cb20284146826a819f029c2c140cb8196002406743158c121c6c18a87b90ea540660d38392a02f07445805015839a2a52809c6070db5404604d82a104bd403e5e181bb18d540362c18fb908ba033242fc89910bd402e45d8808a01317a434f90078b8218fa802c0cd08bf117c2388582a0070f9c212500187d2008a7ffc3a909e60ef27fec5530a753fee2f4863e9ff3016c11548218ca61a723f0c8210fc23f7a3efc7df00093fde15d805504d217041164ff58bea1a72470c65f0b050f5e1d6846f07ad20be2a9850088d711ac22d85828fcf23c441747a38fce23823cdc79b0ade1e8a7f9c60d0c7d237e1d683d6903f0ea41df872d10ba232c46f4355903e0d527f8c0550451230e11282270022170413647e98fd2230a45dc8f1102522c6303863e902f22ec33b47e18fc2205a411c823109316d43f488b084bb192c12e48318caa195c2c147e38fc620c240fc81f10913fbe1d680430bf60f4a7f6c7bb0fb51fe61d680430bf60f523f3c7e70ff1207e478881e88fb166c239447788fa15b423b4feb886e11e2471c5570849216e471885a9fd3079402185fb040d3f9e01d80c49fcb22fc406c8e310193f8e2f0802d03ed3f8633080a904d522ae3f088ab0b691a9632e82688d431a842dc86a49fbf078402582a1042d200e4818802820f17b431e4105820a00440834c0d8092180c10b4bf9814a19641364bf78c26194c3714bbd91d223ac4284bb9977a2ee45fc862717ed2efe476886991b221a25decc0d177e18945de4c0d8c5218ac60646458e12190e32285b70c853f262d58fc888270af47ef44078826101c29d4fdf8cba1b727eec65f04d13f6e7e281b31fb30644011442787ce0fa41164421884e148c2104fd78f721f6a7eac89d1fa723e44404fd1832202aa7e7c8f911393f36215844e90fb10ec24d47bd8b5a14ec3de85828fd71fac43e4fcb8b560f9421984c709293f261f284989f8f10cc23946e18cba09b236fc6e10b821b7a35bc0a704d519362ff864d0d6d3f160b5818f03653f0e2f5863c9f831a0c34a85d29f7f0d141a78c5c9f7b1a1434b85d29f7715443ad4fb9813e028c2c141f383ba07ca7dbc039018d) (ReplayFast.packedGroup 6 0xc7c62b47e58b4616c40e881bb0fca12b454c907f1785221626c8087030614dc212450195de218c6388c6f1102221463485ad0b3226b44d781d103762a645e1903718b60d3428085a30a92059462d87670f0a23dc47c889d0b62127447385ad135a26bc63a874318ae0e3c3b081ad0362204c30d862b031e03a463190a90046446402084208a03314c0b284e9135a2bbc3908153063e14040c1911920d6315c2b8807318c6319410581ab044a12cc0918f0698eb15248484c738e861d6a442c72909ca15242cc81d103762a645e18c5b069a1d9c3c288f711fa23e445288e7110a13e409f911918c618ac3b0488190fe31bc639874110c631c43b28aef18ea14f42aa855718d2318c394862b11021d5a63acc7518d542468638784a0f7239c3ab4c118e821d942a187290eb6220647388f9110223dc6084c7598de31cc3a08aef0a9231d4636862718b606ec8858bc298eb218c3ec8c7118e6316c0dd8bc3069a26b44d781d11532441481b8f8b063e0e52431c86318ea434a63cc4a721f931d6431909118f241ec2ab81d31f7e317429385ad039e436c54d911f18ea2ef65de83a2a123218c891834518f241ec0e985ad15de06e40e78bc5153631fc63e81650c4e447c1d1885111d623a418f8c7f18b242e4848854318f531d663f8aef18fa189c3218c750a9a42e462c838f1ea9447e1ab835b036203bc62a507b90c6448c1a2911f19061dac1af85a720f631fa891d11f18b944763ba87730ba544562658472a1ab15c42c087a090cf23ac4334dc38d12435263cc8631b86448c57788631b8644540e990d30f9a1dc429285210f861b1c353853d0aaa31d463f89b1136631ec63c862b0b4a0f6c88e8c77093e10ac1da8489220e0ffa88ec7cd0ee2167c88e5115a22a448e2ab90d2a22b074c88a8c749b87218c6e190d2a1ab19f42e94dc390c6370c86a911f039e412454d912189b243c288fc1d310c544660b29117810e060a86ad11721a9436e0dc90daa22f074c62e8fbf1906169c3b5835f20f71d043d48901a0f624026e1c86303a6370c63a4ef98ee20e448704dc3a22e1f343b88aef10c6074c0dc81cf178a2a6c7df8c7f02ca40b4886862b18f2412463b849f1b861d3477c9118a0931f343b890489df331644d989b115de135c77c8c55044e446e1058eeea23331644d989b115de2c4462a822704163c1a6e1c7cd18f21dc48168c59136626c42d68aef0f86417c3608c55044e082c88c911b1b86127c63b911d8d1e1e64398873720b1446e37f8ef4a23315ac2b8853b0356015c1f7511790c6074c63a8aef10c6445662e8c7f190618ac2a6910f8e821dac1af91098ebe239486fc9030b4e24043d450379622135c77c4dc39b863bcc7fc853aa01f1dac2d383710e8e1ea2420d03710813be60b285af01de06ac0c781912152060c8148126962305942d780ef025e06ac039807d031e3f62431c86310ff2c44635486390c6403a43ac5ad0d8e1f0c3e385350e9e0e4c079908490c731ac43f8c730ee231bc2c688630f9a437c5778c6d0c4e15242d181650b5e3be42bf910918c641b463384ad0b62226c4518903114a21d447790b90ebe315c39f8517071e1f2c0d886a701a2123a836c5af07ca133c83651098c4e15242d185af211612fc45188a511de236c85c8c57071e1d3c3e586a70de542e63a1875e9df331b42d789ad15de06b40d5838f07221eec07480f118ae314c1128c670d5a082c77c486398de15242c685a310fe31cc3b88aef205a315c3a188630c4e1d7c47488eb113e16c40e887e5095a2a6483fc0f118cd218e43f8c730b1a31b486f877102ca41fc4318557010e060c179879c90c71dc48868c6720fe31bc8168aef0a92168c0b285af135a26bc631862b22120f6c88784d718ca10ac431890310ea122c24480d10d4e06c40d587c30722063c0c885250a6a1d3411390a90306017485c486390c60ffc1da8c6922231554848510f8ee244346338c6f205a315c3a19111221d40b62d7838f2059443e3b8910d18ce318c1ed8c6f15de18ac88786a7091221d448188e510c621bc3ae84030e42017c3cc86650d1e31940989113815a114a888c9af085210ac632868f08f211cc3cc80bf0e721cdc1ea510f98de2bbc631862b0ee216bc4d687c30f8e1d3c3a6839118ae314c113820b1e2a190434487370f3144362d786c701e21f0c29a9084a0ff05942d78c6f135a26bc57785710b3e16740d58c6518d2034407480f101c6319c8868c630aae021c0c1814f20fd443621584a10a92168c31583b507b60ffc2459107a1d6218a43fcc5b15de441c63787a518d621fc3ed5109893a16bc4d689af0966129c6328c670d1e03c421981ab092a11e40c7819107da440e05f802290ff1d042a4910902ca440c2c6875f0eb6186c315872118c6437c2ab876b0b4e059488284d9010e1ea42128183084224041f2813f0766240c633887f113616c42508c6520ce31a427bc4e509ed441e637874118b62bbc6358549220e31b4313910b8ebe44263b585a722122392883cc6f18b62bbc3a0876b0b4e441c884c90312021ea488290dea20f15242c687410b4e239444d875f0b62074424e9107153144160b29104a20f186c315871318c61a3c87851058b5e0d5c1ba81b101de314a881c76b0ae2167c632858d0b4e16bc0e881ad03562a641ab80f10f52)) (q (ReplayFast.packedGroup 6 0x124a8d8c3b51f1945361ba914ca35f1d043ad46398c6618e42e951ad9ec613cc75751ab8da21b342e951a98be60f4a1f7c3ef0a75469e47b84f4a34b1d9c44551a38eae468643688ee9cfb02c43368e7c91ff211c47f519f84a21c2a8cec09d0189466e1f2849280f301e40b38182a333189c3b051978ac6114a632c68918c94656215888aa327149429c8182a3231a3c26b8712a31f00f41e8518d8afe11e28c5c3db11f144662c3853f09660ed488c518981da008a8c3c3d50be611e28c2c1b3230703d407c8022a30318ac85c517f81e204ba8bed1570f413f1e2648fc6902f225440b508380ca18ac841517b8cca1bd28bcc74721e545de2fd88dea2eb21ec4505173894223e243fc3b30845140643f832b0a0145c630d8756a2df107c1d984f6a2db0f94080516b8ca61a7a8b4c38f0359459e34784d308e615f43d04405876a163c20284f6a2cb430c27c5163807a0f4a8b0cbc30f01457e24490990f4d457604e80c8a2b714e40d65159899a44d28abc57d08f5455601b808ea2a71d3c1c787caa2a31d948a4c7412291453e88e8582a29b1aac3d5514b8eca1e9a8a4c6a90f4d451e01c80c4a28b3f0421a847285bf1d2c16f871ea287158c3d351418792107a89fc90520823f6a89ec677115222ca89dc765207f1d043d347f589ca109421083d907661fd47e984f485bb40fc27a416d82da0b7289cc76b226f1d043d4513587ca1252899c43708e944c61ed848aa25f00dc1e8512d8a4e06ca895c5f10d3944a6044863b026204bc210803d224f027406648cb82e6232a7eacfd509e944960d785390b021f2a891d0990911447e24790990f55446627b8fd3135b22742d848db8b1e0ed44d684f68fd71fac46d510d87b64302885c16b004544163a090f38eca1ea2873c1ab21c315fc24d50b18cda1bc216ec2dd027942ae2fb83d2a10b42ac27a50118866124a7fbc3db091d3f8e215848a912705ac09e4005800a224a7edc5990ece0d343c24c7581420332633c65d04d530363b887c29207319c3e148f988561222479c433092923c6355837b0f5923ae1f2841c91d300cc01b84fe91b305cc467c0530a75232e0b68022918b162c63a4875a21a21d240fc5e3103d230e2d78fda910b155c44248bd8e8e439a45cc4cd21e522de2d59084812f16bc04b48af83d2230a456c1e91fed22960ef901090af08d4606425d83c2097216dc1dd1fc508560ef821483c7078c16d421783be085a12fc1e104bd0eee1d483ba877b0ea41de43bf87520efa0f8c1dd03e107de0ee81f68917169424544f989ca13e227ac4e509e916c62d185b08f53169c3d441a58b5206923d5c5a70f551e9e2d387a68f5f169c3d744918b4a1242247c5a5091d12262d28488891b169424641f583ba07d20f7c1dd03dd211e42b8846911b2294446486d914a21b2400c8a5100121ae452886a912323cc448480b91e6202a454c8f31179207646c881c8a3b23ac28e413791d604da40dc8eb1035229e47588e88ca323e4328488991f22222438c8f910e1209e47c88269117240c445483f920620fa415c9031055212e42588ce9133212c45b486190962182218c89908611fce44c87f28fdf22643f747f791961fda44ac8f111291f7e47887de912f23c44624651917219422dac8ad0b69225645385b4912722bc2da4891915216d22b3c8970acd223e4498566911b22542b3488b911e159a444c8910acd1476445851c90db223428e47f591121472218c86d086104de3fa81368433077c10c508b8b46422a833c5530b36419a84ac16503591eb62d387ac9f771d0c7dd44fd8b3a13f2634c5ad18d142462ab9118a0ff1dc487048138b5e204a7f8c1e71fe11a960f486a497f307a45fc442783ce109a209c61308253f760f48fdc90fb16ac43e46e183d21b821e7c3ad079d0f561d683d48e3f13b438f46b783d21ada09ec4ef0279081e0f282068457079c115422d83ce08b2132c1e904c908a60f38228844f079c113422583ce0892282c4e90a0913fe27484fe8a0713a4281443d876210f21e8c3ad07a10f4e1d683d2892b16ac24a43ef875e0fba136c1e904d9099e0f4826684d707a4135426983d209a224bc5ab092d124e2d58492893316ac24c449b8b56126a3e5c5ad0f951f0e2d687c28f8f16b43e342e383d60b8a0d8c5af036106ae2d781aa835b16bc0d647c58b5a1f123e4c5ad0f910e0e1c19094a0e31d248384fe183d23f827e2c5af1f8941e60b18182836716bc0d9505587ce14ea829c3e5099e109281ecc5b004506be2d781aea06f427c3ad503580620232783c38f20a931c602f817a98df135420f4c6d8b8618fa635c58b0eca1d0463a473582b60c1227ec4e90e6a13f2634c74d2069319e39a872f20b1319633e909c98c716ac1f2853a98b716bc8294c578766107a629c4f31ba121ce4528872978743b447e4a9987b63f34200903d10e126be1058f0a935b40fc1ff48f7a1561d72280c50110fd228e07180e9004522062a88599216114064408c6f10c631c457785010a4614f42aa855718d631a4631862b11461f743218c5b069a3e6a451cc710e52139462d85a30b5a16640c4834d0ece1e1447b88f511f2240c44e888f0b62159c24e84a7085241e463347e58842107c2f5860b0c7d1406637886318e216645778c6b0a92140463686270fca228c45288ef2172) (q (ReplayFast.packedGroup 6 0xe149204d5f8d621eaa519c3db094e122a518ca331462008a6a8c031023e4ab26a6cd511a9a129c6af4b21839a2c826a4c4b91a914cc625184a91a95352625684bf1a91354625084b31aa14cbe36183eb0925453e2cf914ea65b10542f6803707a94cae29b840d03054ca60438885030618d429b88df083d4c9e2a384a70b614c962a393238b1616c2990c4d10e194c7e5b0906716c545363b5914ca63b05c41c081b0a63712b435493190f4e142c28b85b122ea122298cc909121621ec83084890a1216c298bc55500fa05440c153158a8e12fc86f53139ca23b341408f48a623099c13680a105354c3e01b85ed082a0f4a986c6590bea0a2c34f4c3d8c4e189461e530b851200ec0665309839a2bb2983c1cd15cd4c169819259a4b2301a981c1bb039a2ba2980c62725ff082c77a52fd92d2073452752fb85c60bda97cc8d711414bde2ce859f11bd4b3e2f985f70f35236e25988da9bff4b3c11b82331bfd4b3e9678dfaa5eb3b7413e8e60a5e73d1c8deced504e23c7a797c65d23793b867a38e5904fa3b52764c59f0d2a1e7a762cc59039a2c32726c033012538de0d18bcd039a2b5213ace4d1d8a392413a8e369d8b09ec7624e4d9cd63b841398f2e9c7738ec13b827d1d9138ee72682711c754bc62fa879aa5df002400c8156a5db073458752eb8a9212e48f852e984663b32973c6f71ff54b9600e800f01994b8e527862514514b8678c8ecf04e23d0296fcecf1eae09fc7a052618bea081a8fdc2331d9d288e79a91fb145612e451151fb897e12cc51b4f35949628a42548a3c9e5b3cd419b83311e593cd67c383351e692a168fd926103ae070454252dda38e18fa762c2811d894b6e3e783a6a5b300340625249a4922d0a96bc6b70b054b562c685b0a3df47bc3af52d38cba099a968c1bb03a22a12967c2351d7d4b360e68b24a59726c40e68934a58f4b1c62a52c99f724a0406252c7839a2c2a962caa103922cba961c597016a067a304c6090ea548363d291ed24194b0696084bb098a2e1a960ca79097229c295fc7130cca0d343c352bd84ae0d2479952bb8c76477295cc5890b614ade1c488a2a56b162425c85b0a567162425985b0a56303ec07b8022a55f00f4956c09d018d4aae05080c6a553079c0f28252a54f00fc28251e58ae2479428152a5807e010c27f52a38b721b72950c3c12441240e3cf89030f394a7e34787128abf157c244529d836215fc29b849aa537136431d8424a533087430c529789b23fba94ac7650eb6427c3d35293800e031a948c6150459137e27087ed09bd4a3e7e2928d0366230c2bf83ed09294a3629b816f092a4a2e21d8022a51315fc0d947ed8aa61fb2943c55308494a162e0863ca5071f441c483a6a50300e401e84fea2471ac41ed842b22461eba451d25f114549fe70181791d45240e3b88c65120549f610d82ca9147228c93dd25f036206bc0b78fd8a4f342743e4527781ca03ac011527580fe01d401152738ece1e12938c09d02051b3e3e286cf0f8d49be044812e935b02248bf48db876a161c7e68871135921961ed88db07fe219443881971f9949b63b590dea4d715f42395269814a1b82933c5270a6e108a932c3ed01da1252931c0d10361498656c81c514d5488604492209bdb1d046f6525f831e05ac0d6525d89b204c2449c18f1125496e3ad90b70f1149660da8ba2a4af072456552558b3e494e34c879e916b18b403587ef116944a626c9128a4a3063c2c1524f8062031a926c4a1249710ac2465249839207345525247839a2d02922c1c9039a2b1a921c6910f3d442e0b7910aa48303bc0d75233a4663aea91fc385247b03bc0d8523b8a4a149c83b51a1a3421d7a91cc5710ade0e248ad923787121f1291ac6c90e1523de2a188f709f148ce0cc8f9aa4631d9c3368786a45f03f40d746018c020012916c5c90d3d48ae0eb8a8ea453223447e4f3786da095c79b52278ef21f2a912c2c304c9488e3398786a44318ec26c8420a43f1a4414d521da43a487c78b827d1c8d487e13882731ca148767668e3504ee3b0a90dc27104ea3d22792cf4d1cbe09dc7925219a42a485e90b837f06ea2f4290bcbc706ee321290ad21306e20df45e4521386f20db41bd8be0a407152490152118d220a4a907c0f3025d48363a38b46a417427c3af52099072481e483900ea40b1eb4826d04d0b61480e2a18551172d105e2c784f88817105c205853aa403182c304853aa3ff161c27c454b9736152c6bb51f9974247e460251c78bd6471a8fec2711e4d46d68da817aa1bf437c2d851fb97ba2d5c0de8aa8a3f306f456451f78b5e16b41ce4ded8b0e45926f5cdeb0efe37b28fac3b509ed40de3b290370f5147ce83085b0a3e31d6c8f7d0330b6147b63a08743169547ae3a0874319ad47a6146904e907b20f448651e78a861ca42c89164a3cb149c0d651e39f76478684f900ea3bf412c80751dd87ca133421251db8e6e1e6a8ecc6c90f913f1e3478fc6a3af1d941bb8fdb20721ea28eac6c72021474e36487c6a1bf437c44d51d18b3e1a3c23951cf8e521d6a8e6c009011d472e35587aca393029401148ad814a22b28e3c5e90f35471607e849aa387197415e82689feb19647fa51c18ed60dd43d451bf914e3eea8dec0a104d146ee36591b98992125a8dbc3b10b0546d602f84209fef43ac7fb51b38d8e) (ReplayFast.packedGroup 6 0x37746de4d9f8b5a0e7c3ed8dd6976b36d45da822f26f6068c8fb8d9f26b6379480d8db104e2369c930c03b24c14d6e13c827f1b62369c050826b00764d362dc8206a3ef0e846da4ddd8ae615a46e587a104fe4df26dac39f1b6a37725dac39f1769436e0508264a1b317bc6e9c03b040d36d69b8831f0b5a36d46e981c706d62e9a6e9c5ad0b5e2b641af8aec9b6b16b42d781d9037e2f741af8c0a9b53072c0e98ae49b3f068c2d790da9b1f0c34607c60d044d2f066c98da504fa36f246dc5eb0c811fbe4d1899f21511c562a688da86ab17bc1278333806a081a124c24926fd01a640787ef00d101ae03582fb8fde203a16dc5c10d3d09761cf81a3063a218a111c709025d068e12e82f30a6615d4174813d05e20bec8fb831b034630ec1178d8f1b4a371c6da8d9f046217ac6d4934d0c1a08ac02a800703ce04cc6d28dbd04de36fc198833304461c540f187e710120b6c6e5819d26c90cce149935705a1097617d91f70636068c1cf829d18760d546de8dd317820bbc6cf8c0f066636fc145825d1b59303e9a691f69783363c1178da51b8e08c46d4934d1b7a0ccc3428dd68447098c1308223178208aa1aac2fb23ee068c61d822f0ae615a43ce87a1074a4dec146828f06aa371a342c60d17ad0bee8fb83290ae6068c2b482fb26b643643ce87a10fa61a141d28c0f26f74dec6c94c0f8b5616b49b0828d181e0b2c30986d8a6f7066c6de5365851a364a9adc2fb1ba636f48fb81a30efa375c3bf83a526b6372c37c8c0f0336364a86cc5af19b333646049021839a2baa66cc1b503762e9265ac6130455303e9b0828d05a12f7e60481b517490bee6de82f30a6615d4174813d05e247dc194831b187636d46cf9365045e16bc1988bdf26fe36a417d8b3917a207046594bdf845e4d140f390d926f50cce6df8dd31b961dfc1994bd78e063fea1aad3570e06408416643338b5a16bc1998cb51a060df45ef43338b5a16bc1998cd906de303a199c37706e22f5a12ec26f066606746c9828f1b961dfc1aa825ca71706ec4bd51f79b7a47dc17981991b3d47de9c591f6a7134e249c9c1b503762da2111c5c50446008a6e3cda51b1e08dc6e350d980620144046822b016e43629c8c60d04554e3e29785210c1a1c1420f8640a71b08ac167538b8ae616b42b493538f3a4d4c3d053898b5e4e1e5f581cd15b54e160dd8ce2a7072fa41da8be2a6e316b42d7937127064dbc9b6d36d17e54e0e9b885ad0b5e2f4c663938186ee32c29bfc60d1c6f01441154dcf993206ec5e54bf78b5e34f43f4c1bb17e1068e71b81a3187609bc2b985ad0ad2375c3ed87d90dca1a443d08dcb05e20bcc5fb8da51b3e373c2f082db0c9220443f486749c6f38dc6de831b034630ec2d585ad1b9e1b7c5fb82e51b6a375c1d287d31b7e0cc490c8d02a6b3184c1134e3798760c6c1948e3726b236a46eb83a51b7e0aac5e7537d85e2369271bcdd7074a36fc1578e36a6cb36fc9a6c3a51bad05b60a4816c834736f40d1877d26b6375a6ccc0550449068e61d81a3269a4d646cc8da926fa4d946c782311b4a0bc46eb8dd30e061dfc6e55365834636649b09365014a0a5c3818dd6a6fb36a46e39345046a363c17793611b3e4dee0ce8d92a6b308bc6cc8055063608929a6c77d23ef16b43ec8dd69bc70dfc67543019b52363c1188da481ab325406a8a9e834747dc0d183011b7e2f3c3be85ad06361f646f14bcf8b5a16bc90c8bcf26b2322a180cdbf054a36b20d1d1f703460c049a68da9055236fa0d1cdd70efa16b40d1831b0fb1068e8fb81a29c6f16bc71b41a38b5a16bc9bd8ddd2432068c5e7537ba6fa16bc1a6937aa6fb0d346474de386360c7c9be85af1bc62f2c64c81c11651378e1a38de2a6fb16bc6468bc9037e2c9a9bdc1bb17914de60288228a6ef0144112534b8c1a08a26f5cdeb1bc52fde5fb829326964d349a24bf78b5616b49ab8bf7268b36946e382331b514cfe023806a98774d1461d43019b9e0c046df4c3b98764cfa9bac5471a114cfe99f9375037606d41958b68a6eb16bc5f581cd06562b6a9a7c1d3039e2a2261dcbb5269e30ea5dacdbf176a0c749b8c5af26e24dce1b5836506be2f429b8c5ad0b5e4dc465b835d17b14dc62d685af06b20d8c5f04c3b8b5a16bc1cb4bc1802e174a5dac5ad0b5e2ed42d685af17822edc1bb8c3a978316b42d7835d06be2f029b7c37d06e22f6a9b6c36f19d50c0614e82af055636641808da8a6d7184c114536983a22faa10cc04904314d9e2d687daa6c316ac2d7809d26c14d962d585af26c701340845361823e04029afc5ff0c594d7608580c6a6b716b43ea51f78b5a16bc1cc831b23ed4d661b78c90976b309c5da836b18554d5e30385ab0b5a194c37b86d8a6ab06ec69f52198b5a16bc90c5345864e0ca49a253538d221f6a9a8c1b5150d4d3e18e831f26894d362d585ad0cba184c371534b8b5616b432e86070dc54d2661c834d184d4d1e44c8818820301340805345a6824d12540d34717762b440eb8a80a68f4d1c0e081c514c54d1e58081bd15294d060da9340a68b16bc9a1cbbb039a2b429a0c1bb16014cfe2d78c33267b06ec5db451b8c263fc2180c5ab0b5e029402a810885ff0c0428d82fea677029415d8268a67300a40f9533780b6015424a53359fca19da999c4111fdd4ab643087f0a483)))) (q (q (ReplayFast.packedGroup 6 0x2323c0c7410eca1e02a0bc765282d50662dc85c90e79505e9cf9104a82b16b47f080a10b061de413554138be217cc28249918b5226426a9c5430a9a354aa08c42b09421ac498c87aca81f1964133540d89424ae2a05cfd3216503b6076812e8f031e043ad40c981420322a04c033093a04c28c4c077025d039e0739188911f220c4475407a80e0ddc1bf8c8ea80f34041b98caea37f46fc47d540589a2125aa01c5f10e7950061f6849aa7ff1dc43cf53fd837a2b329fdc6cb01e6125a9fcc5ab07ca3ff29fbc7d1074d4fd6315858f076a42129f9c0a505a54fc62bf8494a36b0ecc27991b4a7cf4fb41a5825727cd4fbe1ba90dea7db1d9c9f153eb84060a6a9f4c6810ba54f9e47f8340a7cb0ddc89c53e38696488a9f0c6c70ee21f0c9efcc650f3d4f762508d26a7b71d9486f53d987ca36fa7eac4b3076a3f542d853d7892e126c1f284e2a7ab186c21253d3870e4b6a9e8c25706814f3e2fc87a0a79b23a40c153cba16e1d629e4c35b0d5a0e8c37988d710a54dce1b1835d196d071e9b981c717c14f1e356924b0fd61bc2925c6ad249543ee87d875ea32f15748cb48918cd6199c4484781a16e1e029e2c6310c6e41d29e1ced724363c829e0c7430e82331a9dfc3af09d614ea9dec0b7017a008a83cc555029641e2842c54321094e869d08f730e0a3de29d0c7090e0e3db2110c0eb04424e829ddce5f09e638b29dcc5b90b82190209ec16302793b467a18ed104fe3d826cfc16700b90fa607583e91b3d3d6e268920e9d4f0ed43158fa887433a9c1d08f519e863d342798ea49d4f3d6c75384f31ea143be29190eea7430fa402e537d810e4e849be41c786ba071a9dbc425083e17b446f47e3809a00c404847618ee21b243e687c28b6b13942c7888885bb492c3f586f280e315342ca83b50e520b741ff406f8e561c940f187e30b690006037800100e11d663ac850b0ec14ed63d69099249546962c785430c4a0ed4842d0850ec126460c591a4931f263c4c88022a767059c03d8182a76303cc89ac4cf2269457e3a0876b0d52457a9d7c3430745430e2ca83b521854eb60b8838b03614eae07986d7093149be26c926ea753158489b4bd98b1e47d257cc6270c4a2be20e3c35906be2f620e1d3a90386071c53b53a995ca076c53052958e824a526f6c5491bd948c62ca9230a11b151c84651678b3e459a202c54108094e4e0dc9392a6df0d949b74d4d9a923532998c4ad26614cae2f588b091e31d1c478521782d606aa90ac5232655152e901854a89cf485c3d292148863154485c413789ce04da1d5c3ab086136962c38da4867b17dc19e50478eca411a973c60725cd4c2e050930aa2d305c48b448b98b5a22e238ec71b0b92170c36e871d0f9542b62d390ac89fb154c27e53a78ed60d7c89b528b8932125c1f6928aa74b1d343a4907520b21f1a7fec4e91ff9430e39490c309e9431e25383db091140be3a090c7205d4c6e3b5931aa747126c26d539d875a0ebc2e285bd0aa64e729d0c5c50b7a19049c4863ea3e747cc47e539f920a41043c04fb18cde3ec29cec41d083e022431f521989aa48629cdc3ad273315540a984fea72f486451553958db6126a9c7c5810f3d4b8e9718a4aa713136490c537f8652291a9bec3ad075e155c211537b837606dc4934a478376291a9b8c705024a37fc9795365836a261a9b0c0c126b70724493535789ae47429a2c1ed04ea09fc71d5329a6220a4a912c4c923a30eb41d891d0a4330eb41d780870aae107a8fbc4d122c146c624f91b0a3c3155c994516187620ebc8d950b18d221e6a706cdff1c1a3b541188ef49bd706ec4c64dd7839a25326e3c1cb12c1291e0da8960947727f41da8a04945f28ec51783b5148d36fe073843b0929369629f85b0987716448b084f88f1312f48584565899a23aa27dc61b0e150cf627d83d486770cf42b2833a8cb7181c32d85d28f071e0c2ae8788979f02949124bc58aa214868f090b8860336f46d282711b59068e61d825d03461484180934506360ca46eb83a5178a2f046e58dbf26c24d5c1698bce97ef0044062452184ba0ca429081a3178b16bc297c52f15a607345e2452f837606d458d452184ba0c6c6e58bc1045e068c290852f1b8e18341158bf7000e0044064452f845e0974018805106520232290cdcb178208bc12e81a30a5e14846f58031024a0144124822b0b6e1704309832901261074237869f0d461f4c3884deb845e371c306822b00aa04bc3828ffa9b9736f46d2827f1b952fde30685e91ff611bc9c743d7807a17cc1eb425d834609742808bf7178236f46d2827104fe36b480d8dca9bcb071453646bf8d8a1afc2e94da788c63fba5fbcde50346097428085ad05e247dc10385f51b4e2fdc3ec8deaa3ef0bbc12e803523ed3086610862b197147de299852103064e22542c34b150947a60dd8bec979f16b42d79219179e47a49098373196d04260038009021147a62d685af179e484c90c8bd89bcb0cac12e93889bbb02848f44db5824a1c3242bc937039a26ca0efc1df10ad367e10d805c976b0494062453183d209ac2e5802284bb0e7c2d785ad176a0e5c6eb87d91b3e0c341cc937b034615cc29785310ad209743d082df20361be4381868f0d1219f4167861925ca02742e98db1801a033212ec39f0b5e16b45da83971bae1f6412e87911b4f) (ReplayFast.packedGroup 6 0x468e26a930aa17f189c379422187ca4eaa0b9c07702e60882859c4d52909429e39c90bea08b03cc36588b6977f21a4450488387fe1fd65df908e84bf06e412f81bb1a79097e0dc85a904be429c27287290a864e4c44181bb1a72421465f815f0e861fd426584d51a4a342c1ed862523451fd62a187290b221fd4685862523a91fd62a187290b22021c2ab87f49107097c85385430e5213940dc84d71106479c0dd9085197e1d0c82288e518e541160af85a92096221c82283d907b6469469f5085863e4e4a441c25f09ae4e4c85385430e5216440dc85a9010e155c44181bb197e057c3a187f58fea186c3ab908511ce04fca054883a726155c04390a70a861ca42c881b902d2060c09f90b3110623ec7ed9384a3ab1d5c8d388e707663f4c82094bf216606643c150a783724e4c85381bb1a5d429e12f90a727c61f740dc832b02a6190c0dd8d39187a48ca8d2d1d51a49429e0dc825f063e4f8c8d2854d0b361554195815320d21c840dd8c33197e429ca6453e382a61fb292dc6930535479e0dc91a58376342a842d0ef210a107a861c32b186130ee1ed849f0801097e0da81b904be06ec5b48d191a5e16648618d390cda30ec65f87430a861ca42cc925b0332479a61dc7291a7246946858557010e19b40b48325030604fc61d50c384be06e40dd8d2f0a861ca42728599036a2da42d493e3197e057c3a190c309b2021c2ab87f50c361d5c8d388e50766221c1ec841ea1871d0c69785431a32430c68553e3837206d418f8b68a19f015411550a791ce41047ed8ce2932341e4011425f837226449c981bb06560c7c68c8d39186632fc671815f0c4e282c5038599030e16a41a6876706de097c9189181217223d447e8d0b0a0e200c44681a5085210ac06891351a4926460dc939303760cac18f81531a3230cc65f899119c536fe0af8379219d26465058a07141228342aa85990ece097c8c094c91a16141c26c8087276641e4877841f0792008c6df8d250856264447a93e328f2140212fc76702be0d340c3874306de429c16c859911ca239c4018835107e41040d2830506823f6c9f187870416083c325809b04be1c9c41154c9a30242e4685861b1109531e2f985f120c5531635687eaa98700e40ab54c180be43f2a5fc6650cde11dc0608500a97b17cc34e54bb8aa21d0c8d054b98f8a1f0c3648392a96f1fb4179906691e7132c47954b586e6327aa59c0f3092952c626c8424986b18943158c3499ef07345a64cf18b821a72676cced097e129c67b4ced99da12b467854af89663422a24c74323e141468829051283d3e763378f9ca867418499345cd8b9a1a72a16c34b0f0d47d626a83c108e91da639982de80df163c2a184e502be1d0c2d4862b27ea4604a1991a111ca239c1ee883520963f4c181913723ea1da403746b98c4e4fd4a1683db28921c9435c54ad825a04c407294ab809a008aa16c54d285946062a69180a953135c09854a78a861ca46395187a30e11d29a6c03b01420a249a68268a94b01cc9de812ca0b71ca482d54a389ae11da1c6c74f071a42ea642c36719090f2e39d83cb0a095286399871ea93f135c096549d911a2112a4dc433099611e2842c3b32109526640481f6a39f150c8e754978026064aa4ac089026103fe02a80fea54b0f244749281254a01128c5c49f2315524e82e945ea83f1644a0f549189521bcaa47c5290b0552361e08553200201dc20f548b8a9a18941ed84e5234152265de8758a90f164482d5485818204c2a41c09d026147c62a491f0a9031b24a2f47eb8de61fac247547f89b21c4aa3ec4430f0d51ee04393bd026151e69de925ca7030df49c048918c4e1894616406f826601ba35cc6671122231c35c52bba5761b1c3648ca4a57735b436b8ca8a0ab022c95d47518ea24152a3bc2890191315e24e8c56879f17cc1e748758f9a21d2a3ac7710f9a1d841c987c4a8e70f9426793b6a8e31cdc39885d2a8df199487d4c6998d218f28d3c543234d51b625a90f8a8d71b2c24b511385260a443329112a8c73fbca3183d2a8d3189c3ac5467894a3f32a32c1f9065d40061d79000a8c717cc14954618cca1142a23d11d288d517e3a7838d0f9551763a7838d23b1114e3388452a8b7143c44454598c761c32a2bc5e90c79515621585b4a7db16549f6461783be012430b54538f420b7c7de54518e521e12a27c74d0f954f7e3b887cd27be1d82a26c7370e62417285dc7c521761f2a9f3c7670b2a4f9aa25c4cf1f91512631284b50de5490e3b887cd2485511e3cf879d0e5e3ef2a22c42b21d6222ca21c50f11f1510630a822aa87f16f42e2863ea83b16dca0e543d8b8a173c3a993bea87716fc2e3863ca87316f42e2863ca72b17141d785cb07624e52a1bc5bf0b8e18fa8b2c54322c950d624d8701092946661ab91389877150c61d941f0ece3f4c61488e723314976043925ca2ef010c8bb50ff8c4a43fa967d2cf079d50ce3a0876b06ee442296ecc6925b9401e2dc9006a86319c437a542f857e2fe23a5c7510e963ef2a16c4b521f5482e3a091370c4e482a38dc71b0ea550ae112822700b21852a14c7d5074d509e054826ca45b16ec91654258cb209aa22bc1e503d20a42228c4510ab6115aa11d42306ee0dbc66b54239a020df465953ff8f9e4ffaa10c1f90535507e2a190b2a83b170434d541b809a)) (q (ReplayFast.packedGroup 6 0x4fcc13550c98aaa4322952c553254954760c7813caa37197c13542b784160ada989c01104510a061408e5b04fa4c4a140c27f0502394271aced71c6a0a0c98955198e8e0c12a8bc65f04cd545635f870a91d7131c47555138b4a16248ca47998b3a1dc43cc551186d2472a6dfc7431b7d543e3a787ca891b123c24685172285543629b81aaaa1717a4320549b8d96526aa83c7d12a0d54260b281b09e1f0dec1058f0e858b0c34162823f0449198608594e11a16130c69c42698cc209a2a49d07529254dce2c5942c87d302241f4524b8946492a0e3d373038d474e1c391d2a3ff14fc8ff4d538a92354a5ecc54117b11f8e08f87e2a767155c9d9532b8dfa4caa90bc18f242d509e3309426a59313a496450838a9a420a3f7c0850fdd448e24f9122a51b05ac9464a99893e2a62a5ed4bd08e9541e1c391d30d9247643bc870f0d164272a82c71108c61c2aa81c4350cc5540634984d308f153fe1f3841ca9fb129c5b054fb87620eb423d54f98eca1e1aa7bc6d7293553d61f58494a16710cca00483ba16620ec68650b3897e42ca8e9c7d123a553ce3378786a9e3175c00254538ee2517ca2686d328a508862678220a9db17d40fc869ea7b3133c9ec46358c6a53b2a3bc03b28ed53be1b98cb086ff0dfc88254ed8c5e174a055c437015546de27591b6a9d709dc79354e98d8e46e2a73caad095e341aa70d4e1155a131468646ef8c4a1bbaa72c47b08ee10cc27054e38982129c55854e1898212fc55b54df8d1e134c23954d78d8e1f72a59cabb22222acaa4dc0f3291f132c219849690bb1a643d047f78fee2172a3ac433291e126aa16c7670cde50b2a18c4d30e1946e621991b8a17b16ac85e5411879a13fa8ddc4332375100e0328402a7bb10cc263919aa7ab095c15a51b3886613248d951e7886622e28b7c4d1236543fe1f588b6a12f0f9482250858c5e10825dfcbbf21f938962cf9096907712fca4d425f9c4a3b8c1188f1480df20ec2a6939300de06e412f85a92222421487f8085037632fc6978c3302be1d0c272862b2172468447283d907b620d46928dbf099610cca598c98a1ff421412f9393222206e40dd8cbf1a5e139487f8d3922de535a8e8c34919c545be41d86250e86057c2a6806f037216a4a6d91a111ca0f6c41a8d251b7e132c9078c98a1ff06e412f93930376444469784e5210a32fc9ea883a9d77532c482483b80de479c26a93930aae021c41d8ebb037216a418f81bb197e34e4697815f0a86164c8b7813f29ae150c27287430c4e43fa8b7c1b9272601bc0438557063e32fc3a18a0929b2135490c832b276643bc619841f29b60f144728023106a02e46df812901ca326287fd4db2342239c1ec8fd322dd42ce2568d0690774e4c8f38557010e421412f806f09ae474475d81b90b52536482481bb141234fc65f8d2f21660df40af85431075421e2968167210d3aee12f91112725200e2c494108d7312e49ee43d1a0e24162037d3930372097c88888030d7206ec5038a0b1a3234bc69f83d1286202146199085197e0df403743d1900606e40dd8d192726097c8888d2f0d7234e419586250fb60fc432190ff07a2463c0a78e7b032e3aea402c76b22111ae60dc939304be44440dd8d2f10063464a3a8d39100a535c312874302be13945058a070f4a15342d4918111ca23b48d0883511ae0f746df86b8a8eb097c0dc9393100606ec402874302be444469784e50a9a16a4a188085186618ac8d083db10ea3492a18c25f03724e4c40181bb100a444469784e527ab535c3a1815f0a9a06e42d4862b230223948d0883507b636fc6928f5b1931201618f8cbe90074e4c12f9111037216a40c3880523ce0c7c9e081bb1a5e34fc65f854306fa057c9ea8d3929c2200c82581a50f5a034435386a9289634929eacd2f0a86021c2ab831f197e282450694d909b242cc41dcc9929ae22f441a883b11ca0f649ea90b8900b479c9c99475063e061c12f9111037206ec6978d3919c632fc2a1836f02be50c40d28805114e537aa18c1b927260c7ca3a81bb197e338c1b7825f222234bc2a18d392862538647294dfa9b6535aa6ec3490a01536e31390b8a86303440dc9393010e155c18f8cbf0e86057c12f91111a5e150c2728d1929b216a441a888707b250c4a6bc32b186550c63a1815f037228245069393010e189c85c8dbf060a23b464c820911ae535c6cf9431067a1402a6cc1630292060aa6bc49d094608846925475a726021c18f825f2222068426c94750aae14d48c9814f276d53560a184f8a9a71a64060942090eb1dc443a54d19f7203328a2c59f09aa022483383c10e5e108431991450c714e9683485050aa63fba3e2d3a50f89533e1e68504a99b12fc25c8d04a997428c1a0549b894e349a9d4c5f311bd321601485e103e921b61da8a3483e317840f8433da77a049a020c0410679212e3a1908e86c70d8c642483b8e8220ec41c886d120e4ea240cc84b103142ae27f90ab20d151ee383812ea2131d0488451e18b3e030434c949a918f22a446350b3810e136487a90b302620394075910321e142ce04390f501d6136409890b328f602f40a491e0a9931cfc29d54bf8aae0544952548983d6079c18c537386d64dcaa3cc7cd0d921a3c26b870ea8174be437953ab828a00129c2c4d5025947563139488a34b000401482fb03dd) (q (ReplayFast.packedGroup 6 0x20e419395d6961731443e992ed0b1a1d1c3b5900f121641840e6932716162c7c58988030a92442426c8b150c364a7aaeec3292b8b2c8443195c52bba0cac58d55dd83961402196cb211906073459195dd065a5712aeec1cd16460ca4431465b8d1e167c3e9879f09ae1a3c2cf857d0ee611cc389870f0bda196aaedc37b100557660d5857f20d9575e45e8aeeabab242443d918a91b32364474808caba703f48dd42df8e620b7aae6c59302864592640c57f08e50e361c78171035a16041c64b219902573459055d182a6140aae6d5cd2b9f0ca428055cd83a63202ae5c3912a1303bca8455c98d52457c81f5229a45248c2a2dc165035a06ac0778394a2bf457ca2d8904ab8f1d1c3d65073807241cc0ab50ad828642b2928c4ef24a157160e985009f8f167c7e355c382b622f2628c37b06e23142331c6bb0cc51e6639c8798ab83135423c55bf9dde3a241508f1695330ed454c4ee984160db477483351e053bfe1058efe9ddb3b9477783351dd9417e1c491d320be16048ad50a5a14a0bfaadec22726b21d346065237836206bc29c8581246d46de1138d99044a1714003927a9dff0db477f500d803a00840c991b69fbf13348cd440580ce050c20249038b8619023efc1cd163d18b62ce87711205177e01e900c877f17b48b141e18c0618b49a38fde8137078404d80470fbd051e27985df0266051c33983beab7715548314fff805e3ffa953c59b254d22ce027817d0119202e40588b2ab7300dc8d455b78b921a8a40fc4f3005e207aadad18311854f460e98d6886870d0c9e852a780864a9aad9d1690b02454aad8c0ef275956be885853a891f0f6c255848ea23f1ac488f55ad8ed61eaaad5c741228508e61058238ab5320e487155a78a9240de3948741206d56966e48db90efe374216fc77305bd488e2cc83532445450e99386b1113643ac8259143218d33460a184f699830dd47884b45998233445a255a381de228c94088e9024d33460e68cd0a9ab164ca6a52a582aa4a92a33c5970162519aacec59d0b053306ace8cc0a8eb167ca3a50b5a16a067a660c329198156861ba959f920a428c788559d83a63342aa2c16518b6551485454878ece1394394888d11fa521aabdc589094255eaa46c3c50afe15c426a87ed23ea04e405c948d02990f162bf857109aa0f1405f8474a2fb0dd4358876b0f5d3b062cf869922f92a4623292ae84bf2a440e88c1a83db07b4760823504bd07b60f6823704bd566e3a087aca89f089c9ac944eab33166c1e08472ab2f0e4407e87cb0afa160424d8537036556562c887292075564e8c182bf24bd564602a82bb04494b5e7f0865925ad563e04f80c6a98b005400d81028fc3180c32587e097a305940d54bc781ae53121b1c3632b1e2f441ad8bc6ab1f0d641b08bc89eab3d547ac86e71ead5636088810d1bdd0d8e1ae836299e316dc678558ba83244aa6facdf5022e38a2643cc8d17960dbc643508782c6421aac4cecd24363c5aa0fc0f126392f0e3948fdb1786507aac3c19103554b763b892dcab0b2f340da8b2ea3b71a248ed55838d7a466a1f7c073010e05f41f7500b848e4e4210cc0290432402c0f95581a1d6412c47c957f8a2e1e9aa97c7412a5d53ce2cc835329e555de81c9230958f082c7814a7594ea2b1a559c385074d21061ba834b1082470253ad57715660ca453a4fcf9f9e4ae253ac1cd14e955f631584a723dd3c460c4834927a1379e6f3942b1e210d2e3b3834b27a10cfe3b3834d03120cfaabdc6b108564c646af5579a05a40762c09168915722ac80e4491911221ec287849080b7016c114557783a62b1aabad031201d55ce84e8c0caae302d4736556f8d16174aab6c0bb0186008aab5c171035920161ba8804aad3128495c9513113553761a294dc8fc31f844525413a8261414834846f0aa6458aab3c2bb0c1a3fc2ab2c5ed07a9558e137869eaac3149c1888058aabf183402c4fe58d2611da02ccff90456016429d41f79fca07daaaec4152aa14da60e98c06a69f4d3c0dc81b703762ad29a7d34f26d22a1a048c0110012024271dce3b032e06647284e3b9c5a066c7524e3380220024046427584ea38ec14182791c65556e1898248aab3060420d8094aaaf179401681f4aaab4abc6a8841eaa1f05c4a8795538b0206caaa8c5ed0c81553e2ab9001004601ec20f522f870a48baaa6cc492a9a0734582554d98920ca40e98c36aa970e2496d41a581e213440d255499136412c8a65547809a49c2aa2c1232a87063c0d54de581fa4eb20b3c1670fef03a40d547a3810e155c2cd83c10fda1354a5f841f0296400405c91328e2f1c5c53b81cf16d11c5e0e881d314d9051e09984f30e2e051c3d1872c877f051c3fb83be903f1c5c40f41c383862b6c6f28b68aa8338841fd8f92aa7f17dc8b1553d8872126aa9dc0130032040aa9cc13903255076a0e8ffaaa6f054c848553582a64ecaa99c61b23df15248f740ed899e03b2956c0a504d900062ec83fb00024ab41dd5531895a47c2a97c5490c4a422c8198756aa5b0d343b388c4aa571d0c46255299fb6549e47d88a7239d54960528264a79b15540a893ccaa47228c8549521817e04c20d2c16518b606ac097818f2151062e0c5815f06de0692a8fc7710f9a40b271ac5d50c060ff4376862c9017179c40581f485030a0471a53f384ce) (ReplayFast.packedGroup 6 0x290c3948a588b0f082c7724401895e12b4494435daa4e416a038c99703a601c21a1c32526f901c64cb80710686072c4b0832b26f90d0e9788a0082ef073c53a4071a5da01c4888899703a6371a038c0711e6a288c26d89971476354ca1c89550b4a0eb41a18a2b1496290c51b83db09ca36942c39119076a3f5444d889f1f4a1d54433862b110e10044d28177065625921a1c0711e6a288c26d899725da28ec6a9943912aa28bc3b8835d0d4e1ab41a183ad0c4a3e94436899b256a0ed444f89c5114e517c4cc89d89337003c010801d002e28c44e18da528be227c4eb88a713331d0c846435d9f4e288c26d8d53287225541d6800f0042007400b89990c4a3e947d587bb0f6e3e8c1ae835910da27544bf8a3113ae369496388a10ab2235c19290bf1335275695a9175231521b64368a4093333e9c51184db145228946d288a111ae42fc4cc8f690f761edc7a9835d06b225f44ea92c7064a15627d3ca2309b63daa517ca2309b625541d685cb0b8a1b643ed8faf1f4e1aa45174f35a5da167c4cb8071287225541a281d325c63cd45258fb50b5a1dc480681cf0396249c4b08165279227241c8923c9f6b172c2e28a4b12aa295436c87db0d523ed2976c99700e21f7497652f183a6265a976d439068a074c9718f9aa453056ca5d510f8ece169421592289fcb0594a1e434781de2f42038c99700e20d0e0e98a2880e3265c0e98997075a293c0388a3514024d5c26b8a510ece0d1c0c48ea71366443c47a883f1fca27241ad83429fcb135c9ab8a51068e443c2e5801d075a3a9c1358fe4a21f16643b383ad07623f6c3c387290cca11f45204fe591ea412c9d38a5503721b244c38f13872203bc1684ea789ae03047f24a019402265a43cc59b273501c64aa8997149e15342e285bd1e2619044d1862b0372261c43c918b0d4e01c48878a5480e3293c4d1862b093e15341ed80712b6629044ee918111da21a487e805f00ce25842aa816502a6060a43cca4f0c56127c2a683db10f221ec4538867121242e487e83ff274e277403383b514aa3c1c4b0939b148101c631583ad1d4e01c43e68a509e27072c19589609477074c5274a2189a61a4cacc4997932e4bb448f49d38e5254a24cbca0d25e228644aa89971442569c2c689d29443129c78949d3943228843a0876b0a92437c1b883752b89265e50c854925e2265c4aa8a3b142212b4ae8858d0b62227c45394db13a6172c2e295b10dba56caae8d5a7143128ee9c58a3b1e2727e49be8dd69477265c50c84a70c5628ec50e9325113e229c433918118f2274c033831f129928ee2de85c507e219044cb8a190c560eb400b93572a3e3be44e9822b1382082c7898a3b22220cbaae2c9d32b622702978d2f106562532ad3c06f12f5543e0a18bc2a7d31dc4806507b871e543a3c2c785208241ea9c7c17103614dee29f8fd4a68b4dfc4c352f1839a2832523ca47130d244e9bd898703a2244a13ad34504e94bb60e88a0c947b0d349184a01839e249a4aaca3d12aa074c50052cd8aaa13fa4aaca3d039a0ca44aa52cb8aaa5742963c5af02e24efa63cc54718f14afe05f929f810204c2949c571271d34b6657835b1a01327e69686ad193d4a362bf81aca4e31674831513f8d1a4fa2883c83120c9319e0e88a7498c30274949927098770f6c1da842b1876441c245432d86520cb262fd1050e5244fa196c32d070a4b140e689bb83a2299a196c32d070a0e24657832d070a323c3b589bb065a0e041c28357191232ac0ad900f0aa2241c88487fb107254641d28327183608d47a7819902f526ee1968329070a2cba196c329070a31841c2832d065226ec0e68b349377319c2a489bb0e860e141c48327074a0ca41ab858b220a1d94482910921be410430d849d039a317c95f8b2698cf0e141c4832918cd0cb64dd8329070a0e241ab83a5064e318462f81cd0b1a15243a1877d164e2cdc3b5910921be186c24e87130d223bfc1964c5f8a92073462f8af09e030bc497882069dff0d247a74c67839a2cda630c1cd1665317e5938b3716621dac90549bb86520e041c292cc935309b414b4935865224d44d48385258d26a649a832905f24b1c02cc5af01de490491f89a90af60644293853900b21704309826b05a126a6077924105960b4c0c88c66926b24d457782f9053a082c4d491b713763bc2587c7431617189c58549bb86da26ec0e68c5c93770ca44dd836d161d26ee49a89a915de0be414e91b721ad26ae078906d0afe06ba4d4caef06520d5c1c489a9135526d601a809293572c3c630815b117a20e448388f122f20cb462f49a987120ca44d48b23039a320a4d4c35715de082c1948747201e241c41c830502b62c7c14e8aef04161d1c1ab900f120e20e4182815918b6099417f832902b60b5487188a707120be42d7918129b62c4c58e8b1b065a569c58c84e90aa650ac1d28e2e926b0ca4577893502b626d43a18eeb1352082c77f835707120c144dd920913553bfe77589a915de07a40f381eb13563ba477f4eeb83d2079c0778385059538be1058f011dd60cd47854b15a1460cfa585c4ad23dd215e0cd81991c5d196e2cf90bc865b577496588572bba2c84ae2832d253e2c2c58a81cd162e03c4268812f025a00c49468c5b0cb6033294fcb2118a31f4c5594b0b96422c2c58acc5d18aa2c6c807815b120e))))) (q (q (q (ReplayFast.packedGroup 6 0x26de4db8ac903922e824dbc9b703a229e24dbc1d7136d27965d581cd1b01277e0e68acc93b3166ca0849d5a35a3df24e7cef31da608cc7b249cd81de54924e5c1e900120074052927a938754941328191035d26f60e88a649373178499c49b7839a2b224d4c5570106060a4d3c1171cad266e4cd89a58392405a4cdd01514c5265e71e8e5d055a38a24c6cef71eea0ab47464973858649a24aac0ef05a525465f88be90e522fba4a2d3931b524e1a49dc5bb18d924ae36b959690db1b5c0b2839101fa565c0d9853521c1122e03781b9123d0d0e2458a5080e30d0c038937f037628321a1c1b900e10c86037934e80e301c419089ec86471ca494a4321925616bc03885cf0b8a24ec4a28165064625444f28557277e0c843a9834310d90c860388945064216bc191895113ca155c4cb858d0ae22554aa589f32736279c39489732a6227ba4b9d38913350c8e19080710e860c8c4e7495180e225144a889bd0642255425381650a9216342d89143113622744fa90eb1fa641041c4954b212a06c44f9857101a24e6c51989e712df158c6094951928a01c44ea886c928b01c44a2494fa0c60bd427f4945839a251249dc07103a6278a49bc6b106d21eb2495c07112e515a62b4898692531aa43d6450b8942162428585170b6245d447c49178b1210ac98c95810f4e226c28585b0911f1bec37c8f6a90db074448b48018c5243f23aac1cd125d15a60e9897a8803073449d432193e201c61908a4f100224ac3aa83210ad2295c5278071080221b44c6954b14be1dac4aa89d5139a16348a683752af6242c51c906124324c9c516480186420744527456980e24dfc0388321131a0ca4190807112d215a418d89de8ad30c844aa80710802552c52f87d30e8e056c55989cd22fa241c41c88bd064e269a200c32100e225542008a57149e07344b488010aaa4e6c2b485710376265c4c6480194ba07344b48801069a16640c48767075a0ec452284e50a7e3694ab4889b113a28e441f90410f0e19940dd81d1131a24ac4ea84d71d4e273423989b7069615c41ab9094900312bc253892b271228b23aac1cd12d110061908a5d069a16640c4895508021d5443c8a4f147248c488788fd0a0e418495a475586424bf2200c32100e225545278a5d069a06242cc8a4509ca443c51c87670b96007429f84ad0b62227482081cd285a1e1c4b489b70cca06ec0e8898d1256275406089a88643255403883210a92163420084ad0b62226c825847d134a1d540e6896f2a9606ec4974755934a0c842c689550a92100425685b1113a41043aa88011fb61ca40e689588eab25541908401134a16342a484ad0b622274820875510020d3491881cd12a11d562568755100307344b647558b3616342a485b1113a41043b3834d285a07340e88787126e244433280c129f51b662ab83ad075e107420f808b287d143e2d68a2288fb1dac8a44401864216344aa807108fa152428786d90eaa242c83085b1264e12749cb84008eab06ec4c481652a96296c3a0917d139648fc0e889288db311f436c83208a1f11f44aa832114b21d542878a368eab1d9c0c48549075a5034ab4889d09ca41045218fdb039a1c8496589648a1f11f4190850f0db307344b2450f88fa29641a6876700e20c841918879168a1d54a95448b8e522902190c9a50b9611f4525807112aa0eb400780210b8a25842a8850f0642122c36c8a550ed61d043549149120a241c7e988011402055c520814329aa1c8475a834913664d847604801914e1544971875e86432554038847d0a1e25840c48a510ece0d34a878a410b364d6c52883ad0762172c2de832108e611d4060869c86431664525849d09aa50e49718a29064202b4060812508d226cca79866f11fa389c4008179033d0c862a883ad076211ec332878711fa23ec43588a721fa10c403389dd0642268a287c9610312172c52585bd146a10ac25185970a1e29542458a510d360d343368ddf221d143e2d2876b2b91122eaa5936488fb01c44aa85a5134a11f44b08189036a07244c38927137228d4215888f0fa6552c52a876b0e82143c2458a410b6a24148be8ab31391223e2cb842b031225842d28a510ece253c52084e5111e22024a7ca51069a1d9c2cb842b12c2072449381b5130e06242d289c3129e295488289051b6e22224dcc3ad07624d5c26b8ea714a226e43b3859913b2166c4e1894f08e62954332910520721e1a4ecca5112c2003c2e780210b7a055c520873d0e52050c756494f875a253a4e1c3ad0a1e29544a7c7d1247248ec83182f309fd143e1b8837513ba56c44e4448b93b228042938a29247e448c4e4447d934a01c44aa8a2508fa4d5c2c685490376073449789512a9612844b7876b0e82437c4e18371127656c449f447d831215240e6896d0ece0d340dd892f08fa254421584a1281a55a444d850f21d6412c24580d1263a24fc6f0900f0fa225ba23ec96d0b1a152426b847d11ce2274993894f296e25643948c73063624fa23ec3ad07623f4c82087871826199423e895893730d341a489b8944b26940e881cd1221288eaa593e89403154c4ecc59d075a1ce483149d78e82270a4eac165247d27163b5837121bd270e2a4876b27dd269619480709337007400b87d11335265e4cb83892129266e1c4905f020648da4cbd0571fc921b69bf80708eab) (ReplayFast.packedGroup 6 0x416409853c38d7e0b329cac4050fa64e1c8fecf4f23fa3b729c3c31b270d124e1d783b1092601c29c3c3271d8919f6202831b0e0a19f482c8327233e3b16762852ea33f56248cf8ed704f23b0a8cfd58904fe4f0a82cc24d21b119f638287d30f360bcc71d44058cfa10143e991db064e1e6c3989387272a4164387870b09b24ee48cf54bb8142406ca8d879ea957508c5ea8bdd06e2302a8cfc26b25aa004400483a7025a049c16084d9233e024a9f7c0a127dd4b56050826a8cfb101433e901b04d6029409684d9064e4b529adc0a502594b56135901b002200240528093024d41660f486bf25a510163e9869125261e6c39081e920b20c9c8ed873105e21ce4518921f0a8a0284a2a870f0e16127426c861b27724d6c9209305080a1d043ae88e711de3f4c83092d529562e5c5c28b7905f7163c17d4405a72e31346bd8ba71ad210146ac54ab98da52760da8c02a6b70bc499450598fa61a443cd93d314b20c9c8ed873105e241649ad9328a8ab07a435f86e0a88b1c3c30387129dcb3bbc1388ee4a80f0ebc9c08070a5eb4bd47a746bf8d9601c435f4db1803636c29b4d369280e2f341ba8c0aa87b1694a2a54399bde38f411a8e58a82304ac4b9870e9b5b15f4997911c9b2736f46c982771b59501600c800b01994fbe01880cca7d32c040da8bbaa7c313a4ace53c998064f1e0da8b96a77707349cdc1bb15c54e5e0dd9308a72b02944b9942526b609aa9c3d0db04ca549409681270022002426c8092a703134424a537fa1fa2f729becba7036a302a9bdc1b5174d4de68338adca6d3501c5ee5365a30649ea9b0c4b5076a11429adc70f0e1613649dc535781e250129a8c1891d754cee13295252633029c0d54ebb8ed6095c1ba8ebb23814bf62ce8504827704ec0c950138ca61bdc8095005801604ec8024641a402190297cc01900160312929c255299530ae1b88c5e8c7f17bc31f4c25ab660b1c0d84c1f8eee1c643e54c1d8c2a4de22f2c5e5005a001260bc5810ae2494a43ec0f710f921762cf885c982b307c60a8c1706e2307260fcc1f06ea0db46124c1f983e0dec615507782e21d3c83b52f189aa1a6423b52ed8d32167ca72511f81ae447a40bc5dd102d4b1e807834d2aed4afe95f8bbb03a62edc0e6832915a14afe0dd81b9186606d41948b00a537155c8294e298d263a9c06084d714620a5c3fc94271c514a563e8870f0e261b04aae41298afe15c405f84cb01e211d401b8128a50f1ca46c7511588664452643c7cd2161075631284c30de5070e1a28cf4837f074c62241bd838606fc0ea81d7037a2faa0eac1c303aa06fa1b1c363190e4a1c1b6837917b54a1ea778bd2a4f3072c5d152699f7240a20dfc1c326a207640df8a888e2f1c5c0e689c0a4c3029408141f38bb608dc0f942db8b6e0b6a30bc2350546185a92dc1bb17c5352e0e98d4aa47b167c23c4617804e185a709c2e10e3d152e2cf84748a8b152c901853f0a8a2e8a702cc05036a2e8219bce151c0a0cdc709523b8eee1de482e9278a4730db45e65237839a06d46024ec5926a3b12912c1e703d20b3290cc7770ef2416493c51f5a3ea47de0da81bb036e29da8fad1f5039a072454451f594c2074457250a586da082c85251b58d26030423c51ada99620da8bad3cb1fb53f3e25c8fcf246145863368d3897df06ec5f7503d82ca059c81e512383922aa287ec1b516ad42fe3e89234a16b531c85a4a8f83a22a3a85ac70b0bda17ac83150a183762baa84cc1d114f942360dc9368a0bf42a40c14f819e5a3e0282dc599031242d47ed505783a62f52826c1d317b940e60e68b549fff0a9c1a04ff59dde0ab47a54ff1a97a1a827f2c2351e8d3f560b880ef036507de2f081f70ced28060088a009f6b0cac4a24faf857e54927d5c767031252741a04fa785f20cba7d1c2070012509220cc4190c893df62bb84e90ad645dc3fc840f08f113ae0f484ed09d619642fa85d29ea7194c2f887910d3936860cd8da09e6b09049bc4da1832e3682790c4e90a52147c211842508ca45da75ac3f10ff13ab601b93a89d1b0c6c2804e47806213ac277809d295538a62cd847884f738a413d8e4704f2394213dc28304f63c5a714ce5b1e4209dc7a449c98b6e16e436d42fb8a8242820f7c7830f0e1ca42ca8d6080db00a40f782fb00d908663028218938327045b481c9156927060e5871692e34eec72a49158b161524826913a8803272420081d313811006200897103762722200c915139201c4078832d0362059420049159392074448a43bd87f60ef2713c5392ac1321e1b18c8694b7296ca834001805600024d3c11d134d377e26a92be8cc71de43314dc78fa2417a6d4c389246d33462a28cd081db01dc0764d8f8b124dea6a9c28b1fe92a460908a9098db1514a6a4bb58872560a5d5c2512ab1178e2f18ffe94cb091c6c74a5fa72a01c252ec28f24c109a6054826894b745840384a59a3ee01c252bd22500e1291615d8ff10b824cea521c545236928ee2d2944494731f349f04a3789464f1a16ec4a305b928c6060925a945f167ca6f4a2d81124a6a515c59b23e928a61b59380944b1e9c84c848e94471bcc97c8da49403170411649f582ca4c5c45149f3806246724f8c03101422ed24f7c395065a0e7228dc03d07ae11bc94391a8858f0b1c28d49e78bc207ca4efc1c913bd)) (q (ReplayFast.packedGroup 6 0xcb4aeb5077865210fc2408b97122a35d43e88f3714b731ec52d92449e6f3cdc1c4949c9e6f09bc3e881b51806371c65389c31e6e41dc66747c5a4321f1258cd54b293928963548a24922b2c6421f8481065224527fbc1890b3223fa48acc7b172e0c6c667949d122a35ec2a28d772a9635e43b394f311f6229c39fd4db0e7d24565cb89151aed35f6ad0914c96330ca418d8b1927fe10fc2408a3f14822e5c6bb8545199e35e40c48767069a16641938c4529b62394473883f20821e1c33281c914ea030414d82970406095495b834106de300a58cc43f090235ec18d843f090228165cb8d77199e24565e286270e7f0c9c622456794ea07245cb4481a5122e0c39f8d7d265a120486181d30acd211e34c877122a60e3c0b2874f2912167c0608c5b2b9653ec8b486e1114615fc58c456782ca16345018a051a6224542b3850126360e3c3b88d3322a607442a486a714ea211c4519169036216c41e2812901a2226c6848ff71a454c6e6988d3703a21dac53a95b1192e5044acf914c922b24548c8d1690b021f7481649159a6a34c469b8c67108e56c464b86ab122a34ca2b3c567071e46445028a0302ca1dc48a9838f0d32167c0e89169102629d42bf86e10182228c58cc47b078a2c622b3cd311a6e159c44d904b229a325c1c59191aa12319a2b3c58d21160744684856714e9430e240873f265a35f49448b832982074ca6e8a03140a14048619191071e548463351919a6a1d9c0c48d372b06325ca08834b214624143d58d5f03a21a9c691950714e9430e0c4951f1a6e560c64b8ebb0e8234ca798c2632a0536a692f91830361221e0618203243d12062408d7d265a1cfc5c181d31a6236a463343e38ac21dbc002816107c6221a6d4cda90b1a34cc2a488470b62227c4538dafa9b6430a423c4bf095a34248448d228acf1a6406091e109aa48f46918429263512069448d7d265a1cfc5c194c103a606246d4919129d205942c685a31a6a14043b39583192e0db41a58257273621144238d3720c234cc2a481d10b6229d499d8f331e5236bc3dd85672a0e3cc42408d22ab0728145019582a9832e0ca60873eab3b1a4c26b91b39d4e03048d98296a9831a4c0e88a7509ae3a9c06091b324ba2c628c8c1d314ae36a40c48a0323225374a609583ab92319aa60c501192e4e6c8248d36a7371d1c75d51919406295c34781d1232229d43e684d72b92030491e83950afe42528c8c1d1232229d2996cd7d217d46ce098812d265a25cc38650bf83a606ec5f44a5b8182296ca544d7d86521cfa58cc7f90529296e26b86931d4e4cb4389473f839a560c58c928917061cfc0e68c67173225644ab8d7d0b1a53dc5c684ad0a8a2e6c9dd85b1256e03bc52d889f017e2ddc43381270c4a53026bec1cd03762b8cae88d17973e1dac9cd4a5b870a567239fcb190b1a2e0c68b81cd0fa20e1c36487c90a6a46cc038874d0e7e474c3bb89571736296cab7849d2a6642fa68bcb191a2e07340dd95d115c5345e9448b191a2e35f40e6939aabaf135ca4d80711dd6575a9cdc5450b1a255c4ac8b41173e48349cd837103a20e1486f8a75093a575e45180ef2ab135f63b587671af92c6658c81cd0636560aacbc2d5067d464626b8ea7018246449968130a9d30d341a28d34a8230d6c1ba8d3696334a245c18b192b1250440e6942d965a2d041b693bb0712552c5ce834d1e8123fea1688ff069550460e685450b1a2cb45a08b9f17320db49dd920d0ed64c5486f81d116ee12b4acb8a74a7ff167c34c93fe96332c64ac4525381e253a2923c36d1e2136a60e98cbc96334a245c18c6724a61f44a0892470fa207349dd8da9165a2c641c489cd1e6d494e92381cd080a06245968b9d173e0dd43b3834d2bae403c34980c1120a494c14b541189ae1a4c75380c128420a5c94a9410abaf06240e68747165a2e744208b18aba356c463355c989ae2c42944d03906524a22a90c4d7114601f4a90556f8cfe55ba9f5c0c327d5571697a8ddd23f931e63148c78a8b3134ca2c548589aa021ca4255a78d6244ea343c68704c60a5a881c0b9220556766ef88a2ab2f42245c65589839a560e0e98b66ab0307345ce528983a633826b0c0fd25124f5a68bc67d18cd2e0e6b08b8303a6345a5c1cd6106522e0a94dc08725352e0e0e68b82a86750cc485454f89521fd42a743818702228a400cfef129d153e2a780671001457e23e842b22bd55de90e829115dd43fe36190feaac305c40d55559825e00c40965531a80e49d4097552ba6b23fe445b5529a4ca10cc45a5527806a0a52a86c6c72a0f03c42688497116e15fca8654ef9dca08c49c354e58e8647ba3a9cf1d1da609c47a247198e321d4a1f7c18107dd240e2dd89028cfb0ca4202c67d080a48443e9869105e21e6a9cacd9926ee049a806c071280e16ac078900c8cfb1f4c33e93950076476c1938206a9bf0c9c52e48b5800e004406646038092180c45a53879c1209c4701467d880a19f490e9386a9ab148c29286188cfb0c9c33e54078762501a33ec7d323b6081c01a867d05e21e6c37d8130a9973c7c72c82771e8d52f67a18e5504ee3c6a33ec7d323b6081c01a80070cfa0e9c16281268cfb1f4c33e91db040e00d47f4831b1d8a1f4c202810b1e4e3984a5e82771e8552f613b8e091e963bbc7a383fb0c2d19f633e939506aa) (q (ReplayFast.packedGroup 6 0x52460a889d8a9071ab4a485473857a1b8a46cc4e911b13cde3588f3687930f2428154438d6257546af50e58d4e4d5a871d0e521c550b60218420a83f2d14654820b188d50466518ccb0416310224ac49500e10f1e1e38502a7ff3404657825719054fee0f381e905954f56418869ca48b0d149224c3b8a82127c61d535380e249da8cac5a523290d460e98350a36715c42c0935286a30d441a28cfc86a346cc1a84d6f9abe1eac6b786a72a0d0d460e9835119a60d949228cfc86a30d440e98d86a0ab155c82a50f9896643e29e3c36906d62f3265bc36506d62f52645d3c7196e0d6c64553c986d20d9464453c786c20d6464853bb86ca0d7c65951c58d7e0ec48e28070a65b335c626820b195d1116222819ea6370da41af8c8ea633074c5d352ab839e2a82760c0c11d8146160e581d3174118560938fd100fe49d4061d10b2a85016e29d861500b502ee05d80c322164612944c1cf159d49e60e781d315994916aba83a2a08f24048235229871655aa90cc36906ca2c927f1c3db093e43ac7f1435186a246ce18f9038a2931b1c8664ec98b3e1dc4764879f0f3a1a0ca26957286a3423481c81d3039e2b2cae58cab19fa0d141a88d852292334c195954d041646cc904d5bd1e1546ce66995cb1956082c7a08eef0f7622bc6cc906ea3330ba417882f31126484490f81e9277931fe06882b086a340e40e981cf159633f43b381892292293c52683510b2613c463f83a3109a213c41f904106821e1c12a91992b3a35940d2943d1add46663328d7f0cda3594060829698ff572c6558cfd02ca31fc99d915f84ae3c5a8a4ccd306b233f2886c171071e1d3c1738318a1870e4485f925f00e24d9285fc391125603f429c81b0971b1d3c1c787c98f922e343e5506f9d1241bc78b4ff59fea3a2283bc7c90f8e14e4aa9505d87220b4281fc52d1f7140e60e992789fab1b844b993189e6f035c15b4daf85aa429236ec5c30db91b5e36b807120b935d61a2835119fd35862bd81aa9a6320fcacb4d17873e1c5a676cced19f633b46778ced095233d236ec5c90db9319e078948e91e703c44794b9d8c521bca5cbc0f103612dde1a2835116b9211e35690c68e7f144c182417782ee03b469881d31ae90c9621584a30b2e1aac2d38189229a1dac39f41bf81ae123a0bbc0ed02ee34cc0e98d7682ef2ddc0e98b7702ee2e746538aff199e0d8467c8345074621344288835114e0cac0df82dd8416438ca6d417796ee05dc5cb8b9d16ee2bfc0e981691806329c67c834506b6211c5c18325188a0e8c313884d209645346bd838f2b6606c435380d101e20b746b54bc7871e06c2423ccf906b605a407683a3109a20ac825914d1af646441c795b3108e06c43538c7b01a24f525cfc0e900b92e765bb8aff172e05dc0e98c032b9654246bd835719f22e6e9d3834512012e5e0dc8b76971b1dc43ee4b7781da2ddc69b8d2f0902152495a889b20962e3464b914d19c12e360768d2f09022ddc69b8549256a226c8258aff171a319ca84919919c12dde5bb8aff01da34bc85f8c6702ca12042a492b5113e229c44d90eb0ee203b45cb8daf19792e5e1c7915303621a9c06880f1249a348a5c6c0ed217e34ba58ac4a3147a1ab458a4b7781da34d469784810a924ad444e9041147a33825a0c0ed217d05ce0b88fd501de05cc1e288c2965b1dac2d3915e963303f47e5455f8b4a1d0c31284a9211e0f6c472922921d6157a58aca3b11e92bfe076958901da34bc0e58b9695c702f414d4a5b8aa2018c8864a4187b62f1a51fc557010e51ca502c62723dd2566955829292af520c09749158ce22c82439cb151209210626893fa9053189ca724825816a0d243388257050e2094414883f10e6465c92340ed865203b239fc9051212222443d94428923169c21586b11abe241424889088acf1d1caed44538e0e0a6a0f7c56d0afa1e72076c1ef01da40e2202c0b508a503b62b381ef01da56042028c668acf07bc076854510822e0c2b38b9b17322e7495a889b20961cfc5cf81bb0ed6403c89c914d229240fc5718b4106ae2cb45c686a702e256c46b0473f87064f4ca164567839a07be0768cf91af207bc6ba84050acd07be5cb8b191af60c6c50240ed83de40e448a81ef10822e0c2ca854503a21d9c53a873f0fa20c6c9dd81cd12ae25645cd8b41173e47b468b8371165a437cabd849d09662e345bb80f101da4f6490b955900451cfe2a2873e922b07bc2a2891510822e0c18d8a3f207207443b3834d039a29d45a093bb064e37841d38ab315fe55a41968b8d041603c4a958f0a922b210448a8b82947f062481c4915a0721cfe1a68fcf039a2e620f7c841170628fc5208b9719f235dc0c48767069a296c39f87d11af64f2418d8ccf122a403c1b88c7b120a241c8519041107207241a081ef14ea09543328293040607e44518c452b860cb239fc34d1aee2e5c4208b830a8a35d491888f511f643ac45381c914ea4f1c39f4a5b972e06d4601831b199e0c9c62283a707120cb46bd92092b8524569f688f520963cdc8078d7a8e7f300c48a873f199d2456ad8941f263a329c6b580d124952106420843f090233e2420c329087e12045cb818920ee35ec48a8d751aee4f243a08a5b0fa635e492284d72186210463d86932365296e3b58ab3194e47041ba890521463c4452d50c3994e) (ReplayFast.packedGroup 6 0x2a54105821115922ef487183a28423073c0e98aa1154a2a5410583510e86248c54d834502ca1b941088a7506ba49e434890490f9a4a4c85895bd23b606ac398952705e630347509193032e354471f421184160d443a181cf03a624944908189068a1554888815324f2060c2cc876700be0e8c852884d109e214416b82d9106a20fc3ff904110360844182834124e61e1c11e82390a2a144c12c825b0c3e22242f28445102d04d619581d3191e32cc1b083510e8627a4614820b104e33ec313875b19f2150c2c98bbd29b6066447288e711da23dc41a8fd3103a1cac392813509ee08f411d87e700565262413c1d3191e32cc614820b0fef1d6c67c8c8f196630a410583610f321f34ade8efc8f330d442a18d7519fe1ca4520475b8b5e13a42aa9111285635d4777455d8b5e0ebc1d88071277e03c424d87c10361121e1cf8d011a5a0e541a2832b265a0f168db8f02856b082c17f42878ede096c1a04285a0d63fba002c39f128a074c5ab8855069e00141af8351042724049d340b38eca53ca002cd17000a56c442a80b30dca00143fb81d3073e2e9c5978b57071e2e341ad825725a63c62059c855069e00140e9839f174e2e841c7951f071a2cbc5ab835b1e81001642a84872632074c00283911a2e03bc1a8834f12ba2d0c5ab874306b206249d7884d109e214441a8827114e423c5bc8221171e430c0d781b10ae20f140ac92a5170a0c0c57f943d067202ca002c351069e345c0e98b4316ae2cbc3a183590312095c7fb93af174a21344278851105620d441f90eb0ffe209c45382dd248e0cec847855d0ac61dbc3b682d716f208440028b8f016603c47e58b84816702d4143400586a21d0c8478b7912b6257c35682b3056a084c06c80050a12480c244873920ce128c5c2400586a21d0c1a78a410ebe18840028849016620440cf9557050908461089582850f19c4143448783a621541a78d170fee2e9c5d08b4316ae0d643ad80ef07223be43648f13174a3e2412a8fe10b32376c6ec8e911082121c7d5475b96ae2cbc12b818916860d641a88743069e345c1d1884d109e214441f87ff104e21c4453834b248e2e942ae87cd10ea41245c78b85016a4b0c14386650f32151457f875b0ebe13cc30d8fcd093a1c4a42ad0d30fef074c3fb835116ae0d149d3890d10aa2d5c1af83a28fef0d441cf87f72632074c4e0894512ba25845ab8345146e0e44ad880ef21862d0c0d881af017a0d642938571024e36bc03f8545177a2c0251bc1d312c225741cf894513824c643fb86e5165e2ddcad98171071e55e47ea88a303621f7405e820301a203c414c8b8f0cca1a6451b8b8496ef074c5ab8b2f06b61fdc1a281cf073e27041a8826f16860e8c3a1884d10a220d445382dd211e2c045bc81f901123b348d28e088fef0e7c9c981d316ee0e7c4b08ba717422b9434887cd138242c4949919902de1fda5bbc39f03a627044a2918512ba25845d38b772af23c1cad8838f02e256cc8b488a31faa06c438086f90afe02f423c952102612dde5ab8ba512ba2ddc1a88b430e860d7457f95890722430c07780bd036206bc09385270ae223a2ac4cb5716860d64597958903f2564c1d1559f818252a2ac9c767031216644b0895d109a213c41f90eb0ffe410419f83410f0e0b5412a8665052a02b406080b7033e2e1409f8893277a49d4074812f24de13445bc8b8f22620a9c8c55589873e0cba243c487171d560e0b08304a99f05542cd94ceab03164c2cb8b82aaf713cc2285575827e4592a52d4a5025d55ce10e93c2977b2ef4a6d4a41977a31ca258c4b10c4a2902a88d51106d22402aa6d11d29d1550e03180651611245e250891686bb16441ae528b89264a2a588d1c516213fae05c8feaa5e3030497843bd8bb20ef202cc38500b140de2a190369c4f14b47134e35846a38d243ac67d10e947161d791c483e700a40f949f3823e27ca7a9c6f91ea533462c98cd0858b015416254918aaa52425dac4cd1769549e36086bb0d8e01c42e94de986da24026f3cde91bcd202e016880aa10f14cc8434059ab620162696d31b1a5946de0f391b683db017c0f654b983d2564aa3ac5ab28e948ee75881971cd142368008424953b0d641b08a9ca0731d24a5c503185360a44340826c9b5f03bc9fd95a292571d3c495435183a6073c1a84d7782d20e2c6d441bf8d6206fa6b7c89320bd0d4681c923b06a235dc67e8acb068a549c6d78d6f21193fae26b8fea9adf33f4655835b149a293c4fa838f1b0e1dac1d190311add36be846903906a235dc888903906a235dc5268a4f19a633f46558345031236143b3855502a60cac82f954d1b5e224aa95c55502a6432482f82e91125549e56583511aee40e491d908d0aaa29345278165162257241a384d9262e15c40a990aaaa433544a935131885644c282fc16518b6417a8e2c5bd0b9e4712460c8c10ced3c4e3648f12aa3b41d43e5462d8f9a18b2a81c31f072a27d291dc1d320722934527835102ee073c565908d13ea0d5c67e83450746213441f8a4d149e27d41ab816518b6155488881531b0a060c19f90a905aa5472367d23b0d9d53a67de90a692531d1c4f589ed00460e8c426904b12521eb467a86a728014916078944a86cb0d9492254c181de0e440d785712b455276073944aa6f31c849bc51b589ae46d2898c49f2261)))) (q (q (ReplayFast.packedGroup 6 0x84c0dc8351026a2f543a18c090b32073c5448c0b130a26040e1829d000a2f740c4876706b20d741d18c03109a213c2aa8153106a20fc820833f06823f6c3c382d90c961c84393906b21922fec2b68a3d180a1b244208c01232a144c6e683050c0a22aa0e1c1c304270c7c00241c3837204d4604813517aa2f340028135039e2a240e1832b1775070e002813506a21d0c1b083a310a2229c8e78c0302a615544268835041646041828bf502b2445a0cfc087296104d60e98135000a067c18f87e703860caca848357069e0d441b2821319650d960e183470ae254241ab87e7069e0d441b2911104260d1c0c7950906ae03bc0b28c5b069e0d444f689eb185233e485485930746157442890f5114e4604677436586ca27b43ad41c3a7761f9c1a781c28fcf0d443a087a502ca0e7c3f38c5b068e03bc0c787f7068a35d47df91b313da27ac8888721065642a467c8c29024e164c060916519e604fc9fa909119dd1fde3f387f7068e15c4a84835706a20e7c4d889b3065654ac4318c7b2b2a2c823fbc347031e06142b8950906ae03bc0b28c5b06a21fdc4ee89db19660cac854952b0ed64e9c6118127199e2414060854319964424a1e861b0c56333494d8cc88fef0d441b28347031e15fc2b8950906ae03bc0b28c5b0f4a0e7c4f689eb065642a4a958c29024e33e405e80c12b2a24a46798cff19f643dc8d98cef0e424fd23f7c8a723011f9e3f383450fdd1f9e9dd81c386a2073c1098aa8833f0d4409a81c3069e1fdc98d87e7069e067c1a847f7a5560d3c1a8874126a21fbe0e78aa88fcf084c64745e5829e26a20e1c135000a0c7c0e1448780e203c4a038a5e83870d449e481c31736323a0e1d3c9039e0d44243832b0386316462e8fbf1bd24e9a0e1c39f0f4a0e540b281b11b320d44078807101d242549e4819f068a35d40e191b3196630a43588f0f23321b7a0cfc7412a2224040cf448786a22e6c554423b818238920cfc741274e566c49b8cfb0d4e541c67a413583a6067c09a80050476572c0e78487063e2a92243c3512b96179477c8ac9222229d42a1834f15520d6424345e5ab9621b40388391159a0c7c55287e7155108ee1a7816506a2294c52a81cf159e56c462d9509068e03bc66b83570ae215fc0c790a92a5635ec2a18593065631345de8d832b92210487a93d1047635ca0cfc1d3000a04d40cf831f000a21b403883912b960d440e78aa9154a0d141ac87e7159a3be488885e515911f9e1a88743124605941ae8a751b521e6684a857127991cfe798947088931a4ca18419f826a067cad89288833f001409a8d01068a29545298c8302ca0d448f58cd706b2073c5678c5b068e03bc2b88581031e5294854849d024e02b406093d12a5635ec1ae8d8907460d442a1859703120d1442788510ffe21c4453819f18e61c8427994610f4104d60e98134847306440d94135826a0014224873f000a0cac11c4217842e206435a4239800a08e418f826f02ca4cec62d834f06a21e6478b91110fce05dc2c9855d06b20d8464747e79912095c6594799873e0d6a11cc26f000a059499d834f2a1a0c7c11c87cd222256f48248f171dde44843f34239869e0594137933b1e2e296411c82570f321fda11cc3511912323c60d8cad0e860d7411c8ca68fcf56041a894110f32306c6528ca7088a32823ccc2571966082c614475b93d632cca95879919f1051e01781468e7f09bc9ff8d2d02ca4cec1cf831f072a3c62395d317132117960bb8543090f2ef41958a9488930594137933b039e0d3c550915f1551006e00d92d88673032c2cd92c8826b001418f8134847711146ac4211a122052c800413583a6121c1958211026a0d141cf83390476218c1adc7dd1e9d08ee0e9835102ca316c0c48345047605dc2a185930bca32246118b4506b6189c8ea83a30e421ca4427885110a633543ff8fd3114e219c46b87710ebe217428b8ccb28da3324848813f033e13dc22684490de917961ac855d8e86150c1d1884f10a23f4c453875f0c3617944cf8c470aba30f22f2c543177a46045248d550abb155c8488087027e053c0a484f7200221fa11dc1d302ca0d441cf85552222054c2ae87dd2122190c11d8c2322022d1219cc1d306a2084409a8189068a2964a86833918b2308c66685a50e56333cace8593199610ac22294871992179466a472b93b605942aa81532a561d6c0c190910b365044aa28cc9093e3d1219cc21114b2074c1a8813503120d141cf8743067226c462a886316422bbc3b3835d214a31ec16a855502a635ba19cc3510e86543452c81d303120d1411d959d2b020ce460d8ca7194632941ae8445195a32842f2c7cd216214561799090888b150c31583b5093e219219cd50d06b20e8c426884f10a2229c19c87cd1e9d0ce641a882b06b211146258d791ace35c41059181287a0bfc6ab833918fe43da222c83506b21d0c3b3835d188a2e0c6b5820b0e7e465211dc1d3047608e60a99091222215541ac83510472271c6568ca120be46044498d3111c908ee2aa816502a6060c848931718b6267c3f7952b031e224c2cd81ab05d20b943f192cb23520a6a11cc15321220d641a8834507462134428883f114e08e44cf9181144d08e60a991110aaa0d643ad905f0416224cacb8c4a842304d40e781d3154a2a741958351039e074c5528aa1068a) (q (ReplayFast.packedGroup 6 0x4cec29c8c44a167162c9b984ad23e5427e33980b50b3216c444e88712082465c9114a8f83762a3a7f1c36d1fed3a1e3908729299e03b25bac1550793154c1e445958b2a443a4a9c0f111e614dc0d8486f92a601c45708b751702377c95b46cf864e01622c7c7d10d92474c1c391d90d9e15bc74343c78aa60f1a1e5c59b079504461da85410162163ca3381111fc621ba83bc7670312222a6a2c0051a89350e0028d4297e300145f84a298e5216448e790b724e5071e0e38a28987734d46888d2b1876347a823c76b068128963a38a24a07741049f646d58daa4a62048c24b012140be55194db15253fce93b94a49f5700144fd4fa3800a2fa27c4c005154d2f8e0028be2955b00145564f318a9a43026fad10308ed2ede61b806f176d331e5a6900f1675061e0c38bda91c3238461f435d8ed60d725e5d58d1be90dde1bb83751795327e2dc928486cb0d9464f4c57969a0dc459d4a2994524db46634a299452315a797c76b06e2482a789c5a529153c3e18f8aa29dcf497c9b24ea18d4e0d3a6bec76b1af9315e9b78bd288ab158c8cb8c5708a92a661c880ef134e4fec05e927a8e6b1d0c39a49a781de049a2c7c58f1531046e4d38e0b023637ba61fc59128a12b06560806100ca2df2560cac100ce29ea408d543187d176e2c887290a8640ba0f9c5db102207ca748c4b9155d376e07e84dc9a9331746a448998b6e376a188c31111313a1e29290b49cc706c49a74ddb8b821a8a683cddb0966128468343bd80560ef2726c0051525355e0028d569adb00146a04d55823e551a6a6cd4d1aaa358c24f8d6c9c3300d40984d499f2a38641fd8f8c8e3f447438f8fbc924b35244924e35849604c270bce171ca138ae347867d019538960028a08892b0ebc1d884949adf17a46b74e179d12043c7a24df7802247326f4c28b1f4504667048e5102323d126edcd0b093e34926b7d09d1add09ce76f8f2904e6398a6e6c1c9174d30b66168eee9573074455c4da98512436a6bdcd9926b241ba6bccecd1c1208dc7a34113822638225fbc3751a7d19ee3099313238519e60038bf68b6719e42d9867a855b0ab432482169aeb175471a864b227935ce05082891fcd35be9e287c29abb160c05386e09aaf07345b54d319a6238225d5c1d11755353e0e68a6c8227044c7a24d3182223a22693c77124a927060e889c080d300a403489b89a2f001454f4bab800a2ada467c093009f013c46748b3975622cc9004cf983a22ada67ac26f018933ce09e90a899df074455d4c818ae23202616cc2d1d99333e19489b6821b043471581111be132de2b79156994f15c48c64ca582ca06ca413c673104d326e0028d38992b430c9a74c8387224d3a63fc005193131f627090b309c531ee53c81c515cd31de02a926098cb10cc99b4c5d98ca3e3c1fe8e1698ab317462a4c6587ea0fdc70d4c5d98ba3a0c14f8e8698bb0aa41528ee698ab3a4478182a11e51043608681171bed089e11382250b6e001c1034c45aa2e1f0a616c2311c11044e0898e88980700440048092977b09bc1334b9b8b5e56ba5bbc2891e5d2cb688581b295df197430994728ceb1df433a42178c0a085a566c03b008611ea07fc0a501fd2a8612685ef1fe52a7623f86b2950f178499a89b881ff0aec07f4a5f84962972520d2f5146f406c8fe4a2782fe39324f4c24d0c8526ce0ef93471c691bee37d916a91330c4c29d4811902222644d8c6e726bd26462f99162930f32fc64c820b1865261668c8d2f076a342a4c1c3910d9241da4c0c031283524deaa08f9a9253197c9564925a662353c25a8d5c9243340466b836d195d03565368b6100ca2bda069c92101aa034c06e8ab092432a1c5f380d7179524560338abe921b29dc0328b7892031964a1380cf04d921fe43f8d3c91c31ca49e548aba84e2382427c84f1b0224546b3487fa2c23462427c84f18fa19b463b477b8cbe1dea43ac9cb284921ce9c18be490db2d9c3948b6c90cb403c1b8887290c73384673872919d112262d3888910ee2414abf848890ab3adc0cb8e6c90a719c4735485184de1e84a8d919e909f19bc3398d62909b00e401994a8904f02d4735481b9e8220661d28f4e8b7716ecadb4817836e2b323fbd0cb0f591d6e3ad8bea8fcf001405780b5155d1d86777829f1e2d1d6e1908d3a8ea30304a4f432183420c822aec62b22e90e8e1d18a9300ce2ab21d1c06300c230b21cfc4a316590d961b286ab0d5232521b2cd270d62326a1b0c4332b310d761ba944286b31ac425280d727690d463158804869f0e1491780fd2539072e2cc903a800b072c0024213807a11ca0e7c4fd0aa61d44aa641c380e2514a0dcc0c12b8104d60fc8252800b074c0dc80050656001418f81351776070c65b8bd504260d441a78135130e260c0e1800506b244446018543039e2ef45448c0517ba1dac884861b0c562fd42ab808721ee497444294d9007249da1acc1350386411c604434f826a070c9e3835117362f721a2c7412396427ca6d41c38372070c09a8213868a2f720e1c213037200141958135000a070c8888c030b260d442a18c0b039e2a241a78bd5130e260c5dd8bdd06b22ef460286c90ec21f34a3c887518ca2fec600870f09b211145fa434f800a0cac1a88135000a4444601854317aa2f341b0839f1776082c5de8c050f9a56f41c98ef08387) (ReplayFast.packedGroup 6 0x2bc47f18b06967f3b144de4b2586922dec2a48b3f164a29a259fc54929b62394473883520824dcc59a836d1dd20ad2592cb251692315485980f1167d2dee5998baf1fc62d1a0dcc1cd037115062cc907686cb1b941b244958a8251b20c6c495251d04de0c68136841b1dac660416182c20832492c9251a99270608589c0936317544d8419f8aae067a5b9d5290cf12d4e1c78c24962f03b47d1467b857a19ea586c2bb18ed260608f89808a6714cc713499188de26422e8c5d123890f8e2d283e294ff00648024173871605ca301c2350c0529be1bd8f3694b7130c52d4a059dca3afa2b3d1c52b9114f61a6905a843308c410c42b381fa01c48c141b985662eb40dc858d175215243a089b712c60e1407795b112d22d145ac849d13890ace0e882b2856f4874a12828085670c6c0dc82b30b1a14f42b38bb114fe47b419382b71409159e193856714f629a45358a63135b15247974567a41a0e140778eeb248248fc2b885270ace15244b4849d23de16c4313889b15ea477c5794969892a5564451456781de48344b48b4716b642246d7876b06e2151486f453d8a7a1b3c53f453d8b1a4834193834580b2298c53d862723de12b425f92c114e62c6453742b383720e14a1441b9839a0acc77689b716b22eb45d48741068a0c6c5a28b310b1a168c0c4876b201e241448388a710720c9c5819181117a2dec2898889085241b45c88567170e167c34c81b8868b2cc45d68b1d16b20c1e0c483491d750ace0e682b2839f13a416f81ce85673bb49b78b0d06360acc1bb8bb10a922d2c2c682b70b62227c45394db064e2c2215bc4ad09722e548f08b8a85670acc0e88a7b0a920c9c58b42b38b1a2d4c90685af0ed60dd48a6931512164184159854913ae4ad424e84ad056e0d1418394d3170226b45b9430795f6478457e42b7967a478459f42b3864e2d1c8a6890b20c22424416890710720dd490686ab160a082c15b82b301a2095484485b10a7a14341838544a113127425c812d01822e22586ceed26de0c6c5868b4b21120dda502ca051611422659185af16be45f41a482571716167c78b940f2a2e09a486d95c104cd2c7e4e18f28961b0c6c9b78b0d26ea26f258bc1d114f629a45318b1386f60d12586d20d26de16345a98d7d0ed60dd458f8b0d262a275c49a8b13093a12b4044917f162d2d4e90686ab16b62ce42a4837b240a12b425c84bf16a62d448448b4ea6eb35f4955493992721004196858d064e228c57880bd0c4e38eca0491eea6df2ccc59b8549064e2bc418d8b2529b62394825900f164d3bb677689e51dda1f540e68f4f069a2d62776d37528520c9c1ab81cd245e49745d78b070ed64dba183c30709d20b54a158eeca6eb1f5419381cd06364dd47a79429069a0d5c1968b5f16b62bd42a48344a6eb2ce45a58b2515e62d1c3b3837526df189c2a49108984b05c461242678b3e3f84a078266825310cc2659265217a06440c781290045099e133826521b6029c23d85b900124f841ea4d719ae22dc29b6d36d097e336a9b6c4ad0972337c8448cdca6cb16aca4d904509a2210407985290ada15f4096955929a14d7e3659506a6a332c41959181184d49ce24e84a713fe2c42689d50906ae56c468789f719b6344c9e08b110ed649ca9a3d34716c2129c2598b6529362d8a9a3c949129a425c03b8b65220612845b15185a866331a872d2b5230914462c685a304ae1dac1ba818926a2411c2888741108a428c6879061111a241499384290f564394694517d89722092158c2b305621ab4068948f16c935c69058d7d16510b5e60481b505ad1ebe1ba876b0f5e45f435395071ae14cde194925c972707345ae8b49166a4a743b58747248e428c482917d0f5e2e4c35381d12a0e29f2998cdcd159d4c6e34980c109ae329a98cc6cb069d4c4e92b8ba2941b00145065307800a32fa4ddc4d9137652b2891d12316ad4b660028bf2847b082c11e4aab83ae2aaa964c4a71a514aae0e881cd14d54a7e05e89ba852b080c05e829496574c9c2598b6516c603c43a84a71839a26f21bbc1cd03a229fa11cd52504720992164c2c90e190d7e1af83769377136494f491184de26ec36781d1241a4d441968a691222243c53d8371201e3b9c0e589051d0e41049f68a70937748349a8832d253a24e42008b331376072c87988a3120a3a1c82093ed16554a761b8837516490b5e1948ba4826f0b5c09b529b800a2faa944d04b27ca4c12942cbd5036a2d0a93cc00519c549de4ef9098a4e7127486f525d839a2eca917c1cd16b9482e0028b6aa407339c431952f19b542068408adea3e70ca48e7c1bb260d46165b1918516c147363138bc4a3973aac7b084f31eed472629f9374a387074448d51bf83d2472446151a5a95e12028cac7bb035d46362b885271b5d458625f84ad22c22d828c2c1d10b6229b42569161a1122d92511c4ad0d5a288a56cc1cd15b142860e690a095b306ec56c5157929225340e88945218629b403f8a98a27b074453644278aa6109a88bd1810c560194476881d04792c560c487670b322c52213c089145a18ec2138134a21f12fc31291eea1ef065c88c50e39a22460461c50d3863e2f4a860c7432181432e0e88f88a18328a453a4d4f9382353a85dc391035e06c42c08539217542de8df8fdaa16b0744551420d8e8608341824c45a5a6))) (q (ReplayFast.packedGroup 6 0x21b4a86931f264e2d9222ac0bb000a2db45a6850116de07445368349129a25240ac807f071a2ca412b845516ce55e42808b4d1652095c1c7894d129256cc78389c31146543438092a516ca53f47954455871e0d245e181972af256cc4e188a30df2392401d919e88a700145a692bd16510ac6243891e841b06645ec41e3a23232e20acc1cd02b201fc00280bb0b1a2d345b68b710a921dac3a081e31a9e08349af95b109ca2d9462b918516ce437c39c84a1263d083605d8005169a1dac2808349031201fc2c685a31a9e4d7cad880ef16ca331c62b91852ad2241486f8b6116c6428c444849d24de167c34783410852120c239921b1fd23a020f1c0bb000a2db45b8850102b201fc5b781e316ce00145a681d114da0d2410695b10e42315c0e5420d800a2d342c68d4f26be56c45b28cc7230a241481d931e83c714fc2728005017614045a683490ed6062403f858d0b46353c9af80ef2b622d9459d8cc718ae1d1c48290df1112120c7444159839a01fc00280bb0a022ca45a68b71041a1dac1ba90a3120a1eac6af86a716ca541c6a7407f83c6056400280bb0a020ac40e68005169a062489e80ef000a2db42a4894d12922dac1c8925f0b1a42fc86181b112d22d94003807f0a4e14dc24e8127298216c4056910302ee226c44e8b6309b61394438867108aa544a158c1cd05610d162b8907c856302ec3ed80050a023bfc5a641e38176355c0e681e3068a056400280bb0a0216345948b4d16da095c1a4913d0a920c7459d836d22fa2c7c5b191610b62226c41f9247067615841588c451e650ac616a8b6d0a9216c444d882b113e167c3a1894d12921dc42d18fd71fda0ac410482fd23de47c428e861b0e420f6430c87a120e23f020f1c0bb03c50d1605d8d57039a02ec3ee80050a0206542c68b29169a2dbc12b818911fe3ccc1ab89c283c700140f18500855f20fc1064195800a0d4c0ca415982b202ec197415982b2073405d80052b6244f20acc005017614040ac838f03c707340028d711699056605d81cd000a14045948159169906561a48ce882b30d2412b8f17055e4b4c7a540bb864e0d140f18159070a17440ae81950fa6476c34890b125261cc417982f105d2487c908889303d2098c05d86bf2a2a51c4387860d0c6a376c1694195839a0d140f1815908a6057677585d1070a06545594159868a05640ae954b0cfa0dda0aec159068a078c0ae8587039a2ecc4b5896d07121f443e245878b72081417fc68d265105660e681e3068a0bfc3e990b10e7203b4390831b02b21e940e892ab14f637b40cc88e888a7057484c42ff82b2057493b4159839a114c196835706360d1433e815d0b1a2d745a48b070e8e082c1d28baf0a9244e44eb8805120e127430d88390e220bfc182935905aa05647ea8e2e88a7078c18d83450cfa05740e691b70f4a121c5ae896b16922cd4583929d1146082c78180bd033639020f1c34503c61b3c0ae8c5124ed078e0ae83450b0e114c0ae83450cd21f4caa5867d1dfe2aac0f14669a5064972229c15d068a114c2c3cb210cfa29c2229c3450b0e19f43e981cd08a63bfc5ad4587863605745c983448a27082c1bd8ef083c7078c28987d32a963bfc5af451396ba2ecc3e88efe88a726f43a081d125560c1c53341e39642552c591415d868a05746e381cd068a05742e881e316be2d6c95582b518222bfa0f1c15d064e0c6c1a68767068a0e142e881d103c647b44628a290e4203b415a837714d2243c48888651dce2cfc16a820302aa0bda15ac385247e463492041e3870a0d141d381d1063617442c3896714f6065677380ef017a080c229896882bb0d1494181cd06360c9c2c685a312622d7c4a18941164e2bd45ad8b390eca30442a4837b22f2082c5aa9109120a241c48586230c56187c82088a710722d3c6399519056a1c84391851302ba078c833883316a221242168669111a0654a7c493186360c9c1a688e9903246dc3ef8b37169624cc58447dfa53a3d022c3c34d176224443ef43c5915e35ea157c2af2a4a3c5a1a2c1b907124b6c1a289e503a20d140dc831b168a161c1e281cd16b2258c53c896517520d3491f9241256e1d0c54c85270ae228a44748b98878b0d1418d832703720e240e68b4516b22c0c598834d04160db41e24587868a161c0e686cf14f1161e0e6834506362d1419381b907122d645818b1d1662095c4e191b70b0d0d160e8834490df087415e951c855f3d041578e88868b073419381b9068a21bc18d858d217e00cc53d8a6914c62c3c5394033a17e01c41c480ef1dd62a6495b8969024a00cc71d486f864e06e41a2831b126229ac0dc8389236e16345ad8b390e8624e457a874307120684313820b23de3bd424e84bf097212b4a1b896901e221ba498c327071224c41128d99289e05bcaa9493187124b6c4988a7d14ce29a4531834d12670db4563493187124b6c5928549127a2bcc4988933160e1d0c95b834d0ece3f3c4628e8715f524f61c492db127a2cd45a4836d21ad24f6313854907120d347e79175127a1d0c49c893f86da3d0249ec93d127e2cf4599ce87256d2c965998baf168e2c141a6911a868b1634592831b064e01641a28a7b0e8629a2592c1b906362c9419381b907124b6c8db8b3f15ea2ce4593922f04160d4c7774b2586360c9c1c489c325b646dc59f8b2515e6) (q (ReplayFast.packedGroup 6 0x1cec3ee9111105620ce24e883b01e206c40d587bb0afe125a415c45302ee0a543ee8771000a1afc321807f2b9615240b2858d0b62227c45387590e4220ac419819910ae3ae4092812109b643bc0d881ab0f764382419ceb1247613cc8c78f8e9057167c002885d0f421404a6e933b0d2a4bcc6e9923a8edf3fb44a9473f88a60a5403f87db0e770014195864324661afe4488c351a19114e14a800508a62ae2346c74d0e923ef43b8925510ba1edc39f4669852a15060028ab88a3b256414d450b957a403c5514453800a0a5428584531a82120c661807f2b96327450c8a1502ca316c2c691111a660cac61b820b0a3a0edc2a09091010e053c0a48601804640045cf4541800a30dc6a08d0f0c8618a477a451d82ca148c2ab8d0f0c52145451186a71a5203c48734515a11612fc314940a8a17114c14a807f0b1a00143ed8d411a8e1dac2418cc328b61d1c1b893151a1e14541a24483863e01fa22ac0f12bb1114e14a815906b50f8e1c28ee687c3226c44f904b114e403c6c58c4f2302356a106c16504190ee63738f68876f16bc6cc8d6128550d060cc819b1c610a56194807e841b06ac6cf8fd883c747f4a5d92f4839f078c65d41c38b3e23cc29490bc82b30d346a24137800a34d41a68ce081b300149a440bb800a32c41a68cc480ff02ec002807f19ed030ea3282f680ff073405d80051a9e073c05d8005129a2524061807f01b2482c348862d20923be43e68aff16c6161c85887210e62363ca938b6109b21c3a06cc0c3039e1dc405d800516da15240e18b3b00fe16340ac889d113e21c445394db15ee534c5b184b901b22d9c39c859d2126429c274807f03f202ec002894d129216bc2c6915712020a4488980bd016e504c214842b114605345b287bb01d2500206cc0bb000a01fc0e781c316762db42a4858d02b2227c45394db15ee534c5b1889d11361d0c06184b900fe07e443890eb107e02ec002894b128e06242c685a322ae2ca41b6829505260a6c12a9427015a08342b1876d232e113c33583b507722d848368b650d5a492c8b980d90a320f841f18141026d08367e98189000a0edc1a0820d16c10a5625c807f03f23f4c43880bb0b1a168c0028665052a2d8404483b70ac6465c88980ad17f2049a1dbc5b5287a10a48368b64852b2f640cb9360839f02ec0028d4f017600145b78455069a1d9c0e18b3b0186062403f81cf16da1524a868b650cd215045b1823b9b6e55a20e7c0bb000a2dbc1a6876716da152403f858d16d605647e7889d113e2d8c82088a701821e1ca6d866528422bda061c1cd039e070c03f80bb0b1a00144a4894d16da2cec5b891ed0a921dac8078c571a9e242c86f80ef20c21274097955902b204b490580b701864d1a0e7c1cd0176070c1ca81cf00fe00144a4894d16761afc3488d4f1f4e228c0fc8ae2839f07340e780bb0fb206240e1807f0b1a168c0028b6d16de2cec5b891ed0a921d9c1a6900f18ae1a346f0890521be03bc444849d08a63a54214920b090651ac5b241cf839a14720e1c0bb0386001467b41c3852a05c403f81cf071e1d3ca44823b245224ac2b881c28477073405d80051a9e001405d8b6d0a92163414a81cf2a3e2dac0ac889b21d625341c781710e9e52243b8902d0f960b7c03f823b0e421cdc3c8879323562d941db873916cd0ede00280bb16da15242c68159113e229c44e8fd3113643ac594894b128e1f2c353818900fe139427c84f5028a05041d9873b16c60edc925850b2ad245cc06c80db0eae1db43b786008e770304946847a84770e3c3a787710f961a9c0b8885d16c606c406880f1249a2d920e7c189052a01fc05d80050e761a440e7838b245217442c090a70a8a2bfc27281cd12922dc43b58de51dce2d94443956916c5073e14a873b039a06240b8807f017616bc2c685a3000a25244a68b6d16e22ca42a489d70e821dac8e089051216353c8308b2b16c2073c5b384e5111210a48368b65281a08ec5b1473b852a01fc05d858d000a1f6c39d9229068a305c39081cd16c62db45b88b6b0e824baa39dc0bb039a1afe2c6800516da2dc45b58b290a9255240ac4295839a0a522a0cea7078238a214ac07f017600145b68b6f169a15243b3834d03120a541c692290fb22dc42bf8de10a821a3498d884116c655a45b2468d800a353a2a0c00516da15242c68b6b02b2226c82591511bca2d9214ac0bb000a2dbc5a68455129214748c882950a821ccc39d95272b650a5605d800516da15245a6894d12922d8c0e88a6d052a5034a868b64852b01fc1a687670b1a227482087870cca0e3c0b88c5b2b66228c37082948a8301fc05d800520ce38a46a7451d800a02ec5948b6f169a11540c4834d0ece2db42a4807f0b1a168c3ec8b711bc2275c3a0849d2382353c482890b2082222483087870852110c0ac866516c6482cacc8e2888ab02ec0028b6d0a9201fc2c685a310da2d9c7ed84e51a9e23d447e854120c243b40ac85b109ea482c22083b31d4e2d8a229c00516762d343b3858d0e8e315c963931516c62d84060938482b3422c872407f839a056403f8005017614045a6834908aa3be43e6904908a62d8c86d957088ab001405d8501169a056403f8b6f03a229b422a8b3b0a3a2ca4334c0ef21751476002818903a229b43b3858d248e0db4422883f27ce418447a8fdb0e42) (ReplayFast.packedGroup 6 0x1cea09bc0bb052a00148e4809901b201fc09b95d3065607440028aad157a2a7c1a88a92826f001414a84830b1a472404c81370b62226c82581d10a1504dea7194e6817719a404cc07f017654dc04c40dba122052c04384d92712059498b855518b6073a04cc07f02ca02ec98b855501320a540a9818301b642ac2b881ab023e38ea06dc15322220cac2aa80050b3621e4835952b0e4227dc4ca855d143502ee03f80bb02ca115404390910aae036426c809918b60a542c68005063e53640a780db276e40042df89ff13a227ec46f8743094254cc21040db80fe02ec84882f3063e04fc04c80d9052a001421f84811786036c50d868f20924354a2d40dba712159c0ac40bb8132036414a807f000a120c05d81eb0b7e00340f289d1140627dc1ea874302ce04dc06d89fb027e363c39082f6826f412409b4167800a280c4e98a1a826f135c00289d128b6287c2b8857f06e2317c239868f143502ee04c854900fe059462d80d903120a542c68005084a0f84ae58a592a1a02ec09f814f0292228c011835701d2059c19f8211234a12046918c97026e34d42d88767113655a451d883f1ffe366a108c0051786084219fc5710f9a490c1a2850105ea078a05dc0d900fe0f84a868425090602642a482950b1a001419586011a0e4ae444d889f107e229c19f80bb197a34248c08c30867f543452c816518b6001402f807d21525514451818f11260d5c0d582d501a2047c19f8c3b0f9a0d047cb40bb80fe0cac06c83e12a1a2964ae58425090602642a4810b052a05942c68005232643bc3008d072572227c4538453069a537405d87cd190e56f45cf91988177001487180ba88a700142c686011a0e1b9422987cd1d6e4b3c6068e211f2e3e4c90481450dfe48cc2ec83b50c0518066828cbb185e144468a43e1884a120c04c854900fe059462d80d9052a1634002945b278215c42bf8581031e403485483e1027e053c4518357072a210468992730d5e49b488c8d3687c301fc14a848328b615fc00280992782152406c858d065643bc30086af1a0e4ae444d904b07c232f48078d3687c300149e0858d1a0e47c439085492572274c35f94dd23660f8405d46bf800a341c2a492b9113a21c43ff93c10b1a47c4390818908a646cc86a85010cca4b0c05a957a8d5f341465d8d151a42129c4e2460181e24e02212c48300fe036414a843f2b3a1204212950d20920a54a6e809900fe0cac229c58d000a114c6628d11187234ac288c7432af9114e002876713a623843a18c20884b159c0b284d718b6516c1ca8487031e548a108cd1f223234420e7c9f5162208443008a2d061a0eda04cc07f0132036426c9389052a001450a8b1102b3021c848855702ca316c195814f02920c7c1db8600813301fc06c8295013215540c48165000a0cac18f911102a630dc50a8a19198605646a2818320be1d9caa2889316220b548528c9c81b727dc88c89fa81330a540028099039e343c69991191a3902662418295000a472403f80d9031216345098a171a1e34cc66184e5028a05040e78d1d09664ae46c783b51136227444f90eb209621c4433900f1a8e572ca868c9d1a520f6c8c5956922623f341ff85ff0d5e1db404c80db29e1073e14a80051a1e285403f80d902ca159c26b959d193a1404a6e933b0a22095c6a38f2b2a1a4b2207dc5810251036614a8005084a33e403f832b00fe03640a4814f08a610940e78549052a163400281d101f6120c2d89033205d03ee48d84ad10561afc55880fb1f950366229807f01b210940e782950b1a0014195848303a2155c2a4816512362a4c551902f0c4e1d0c47291ef209612b441589a92766142c558859f0d7e0f9421984ef031e1ef492f46bf893a1314256882b0db22ac401180f71f95036603f832b084a114c14a807f000a036409f81530d7e05da06cc425039e114c2a482950b1a0014241873f02ee1fb441585b1113e229c06c94db216903660028c3901b23f3c617482b898a3a4239fc295000a13c40e8873b95762a8c1a690c0884b01fc0e7855708a60a540b2858d000a316c848808708aa0cac09f8153029e052418f82f300e205dc5e1873b084a283c011860102ce0edc1a295cb0fb510960b2845500e2021c62d85570e7e186c31389952002008c212842302ce13549d490d48e7f059422a8071212204fc0438c5b0aae20acae583b70c0226fc51189fe8e7716340028d43187234ac5878cc4839f01fc19581ce8d7f2f0c67741cf88a616342a48005052a073ca7085b1113e229c42241cf80fe0cac03f816518b6114c39d813f02a605dc5e18149029e0a542c680050c861afc39f84831056073c5a28a0f14221d0c01188f723de059c39088330689073e03f80050b1a0a54229873b027e054c0bb86bf1786190c39f84831092073c39091ff11ee3f4c3a1889d211632e20e7c6bf10561dc442e94cd23de1d0c0e74849a9ba3d1a415c7db28b64f041a2872111ed1cfe00287dd1a223e6c88c94dd0336347c0608e7a8e771cec195807e8e7716342298549000a0a5439d94e10b62228446b889f114e1cfc03f86430d7e20ac888877102ee2eac42487210eb1212642484e31d723e547d684f3033a3e948c78e769093167c8bd87a0908b0a5403f800503a22ab454991811e1d20ae32187dd24651cee39f8453052a01fc0b280050656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7419487d5285227bc924820b0a163bf21cec0990739142e45793591b323c9c7bd82a71d1d0e7627b839d01f64da43ea8f5c89ef13dc1c482ea89ef08bc285832923ea46dc04c9313045e26dc962924907c213dc313820b25fe3bbca0e877f1ded142e117832923ea142c83386430a824c4c11791b7136e4b1498092488a8302648fa450b81da0264285453d99fe32b41b68cd48a1708bc8db83e10a164c4a288c1c91745142e39484f79df64b141059248890739fc0ce8ebc88f302040938131099e042222ac2ef27490c8e2a1832288a71d048624441a7fa3022212c1c1245507160e28aea87c3277c5d2437f817a055471d4345ab860dec41e9178839f0c6c0e78c0b180e2b945e68bd5181247ac1bd95c3107a43ca0e7d37b036a2e8c0e78b2f068a2e921a8d5c306f620e44839104868b0dfc41e8dbe867f026462442eb865247d2164d34126850a168e78e04842307345dd93012b09073e0dd8b4282c30bac142850281f70ca404c90a1039e06ec10881cd03a2058418d832901322b7c5308099069a15247e78ae701b60c9c95f80fb125e24b456b858f0fa22b541e289ae81f702641a685491f9e2b9c56b87430ece163457680fb06e22b7486f84a115c2425c1ce87de856302640e68ade84230744108423b89ae28c43498ea703f21c4ca2283c12aa10846194809915b2073404c90a1037608440b0809914c20c6c04c80db04762b7404c8ad7069a03ec9cb87d11e9d03ee8078907114e460407d423b8fda0f04833813f1d4e0bd43908ad30a7a02b45158fe12439084604c8ad90376026485081610ece0d3406d80990b1a07348e7831b15ae03ec3a185490c4e1e148879378840b0394096416785360a5c102902681b7074406d41618652059a07dc32715a1036e0e781bb01b60584194867d01f5058607683290475036e194816104220ca40dd80db01320ac43e7832725ba0734574910115a10ac6076823b81320c6c8108099039a2ba456b874313a5084604c91f281b7036c0e7c32902c1059e04c930281b70ca40dd8099272e02640b380db01da14fc18d876b013216340e691cf039e483456b837124da4c5425684b915ba420406c41cf813216340e691cf260a2b546be89d70a5e12b425c80d923c22b7a0b3c0ed01320c6c8508099039a2ba46158ad682c3026456c40fb8132036e0e68a6081b302640e681bb15c1026604c8005052a03ec03f911101b204dc2c68ce703a21b9406d8aa719b60c7ca86832b1962337c2888c2681f7074409b8161000a01fc14a809901f6339c67590491df227844f18ce1154e3374a86815919be336c87b871481b303ec14a8005143e03620b0c099052a432c04c8295000a218c07d8ceb19ce04dc03f858d2a1a337cae589e313c2056418f8cdb1962129ca2441378252026414a800519ca432c2c68099052a0014673854926da16c444f88a700fe572c4f189e102b20c7c9a88cda82530a5407d8005013233aa06dc9e119ca036c55340cb84de032a07dc1d101320a5400289e10f4a036403f911101b2026414a807f02ca163400289e31f12338462d813719b603ec07881ab0ae215ec2bf8581031e04a48548cdd1b1e4464390813f068a43bca1a87da826f05648488087068e03bc17990f50fb60d1207dccdf19ce336c09b93272b620cac44f8cb10fde309a06cc1d101b203ec04c829500fe00144f18f89068e15c4a9540fb800a0a5415880d9013201fca818f8881b30a5404c800502c233ac04c829500fe03640028ce91f12339c670950921220d5c09f905081b3026414a800501b2278c07d40d9852a001404c807f0b1a218c7c48ce719c2336c06c95b10ace0cac6c7860082c30a5404c8005056233ac0b08099052a01fc0ac8f8882c3058407dc099052a01fc0b2800510c63e246708cdb01e2363c0d58cdd0ae215ec07d4161800a163414a8099026f32346738cdb2b56337a06cd20319c902ee2599324813307440b0813700fe054c3f6911109e202ec2a4809901b2062414a858d000a2aec557834d0ece120c0e78aa30e421d0c864856d02ce22e411d8ab082cf2a8c55d87670b461f6455e850b1bc20dc4482926d208251f4444416181320a5400291c303a2120c0b380bb026e026406c8189052a01fc2c6800514ea084455780bb01320a540028aa30e86036403f858d06562a4c0b08ef90f9a2a7c105920929ba0664643872122c905860028aa30e86139448c891d0a9206242c685a3157a142c3b58371120a241c444926d22123f4c4538839085a10bc22086230c3e31cc0b084f70e4a05060a093aa84231394551891f0a92155c0b285a309a6167c3479049157a142c3b58905120e22247e988a7085211e451783b3078631cc85c84f70e42186c09f90d50f42060c0d590951b5a0b246aa416783a202ec03f8099063e059a09bc1d1026e01fc18f8295013215042a4858d000a2ab45518aaf096616c444f832b114e4604549413780fe04dc18f8295013215540a9854109e241ac39081d1039f0a5403f8005154652cc3a1952c826f026406c8295026e02ec0e781d1000a2ab453a8aaf04220ed46c787cd0e424b3c64394dd1f2508460028aad14ea2abc9438aba839f02ec09b8295000a472404c8483278207442c68005155a2af45518aaf0966271209bc09901b202ec2418137209207440b3c295000a) (ReplayFast.packedGroup 6 0x2c040da831b1776308c5e28c3d03ee0f8c05e8081134d07de06c81cf185204dc003867d02ba31341948b010636308c624874106e2056c807890710720c0c16c83050ff624147e98c47178a187461e861b23c6175c3b589a1133a1df460d86ab03ee03b439694b711ba504444a825b0cce10b432841f78e42308c0ad81890b2633441d98a431d82133ca08839f1885073e06c815d026e073c6c38cfd06520c6c6699305240e2e8c0ad8a4d149e1fec41c95c319560ad41f180ed0a8a07da0e7c0d902ba04dc003867d039e0ca4108831b23d6083c1108ba1149629245a2815b06e22f1480789071072570c182832d23f6080c45142218ed6189c1108551239a1d7c40288e51912412c23e87a71d423332110c76b12c22d0c1b8900f2212241c2868545107222f415a8b2e841f03640ae91eb026e001c33e8a5314aa2e9c6c18cd70aa2056ca6d88e511de20d43fe820f19ae24849968304842304dc003815d01b2073c194867d13d627b46808cfb16ae1d0431385510ebe2394477904b0ffa0c6c659815b11e2323c107c2b507c603b40fbc0bd028631c44d341cf81b2057409b80070cfa0ca49bf831b039e302c6028bd5239a2b920e7c1370cfa4dfc18d94230b5206249bd876b27ca4a240da8907121623945a18ba11072536c16e94692302141c2a28b2f0e422de48338b850b2e0e7c4468b8f08524ec206cc29501b206e619482c881b30a541949305026e001c0ae83290cfa0a548e7858d0c4e06ec9848741161647bc06c84b923c20ac20aec0072a96057406d81b906524fa20dcc15d01b6001c3e793d3070656f4aa581370cfa4b741948e0524b2189c0dc81b504222f520dccb4325fe2cba0aec0070f9e00ce3b89092800f04dc07d8007006630a4625834d257e0c6c0ae8c15103500ce00380fb026e00cc67f8d8903160ca418d815d174a33546c28cad0e8e4734ae18d811072241c3d7418b81f60b5a019c00701f604dc137859900660ca418d815d090e057c1a681b90316073c4ed8cd3191247ac2a891c1100a241430d86270c5641045a28cc929f207dc33288a3074a51fa0e7c34513de0f820c5ccaf12424cb41e2818a83732e9c5a18b2f253a0f14105818b873a0e94781415f99fa34045ab8cb306a2323a019c0fb06520c6c9bf9285069a4c1401981b5181620641f04033869a06248f5859912b6257c5728ba72846057c8eb928927ca1c9c39188f5120a241c48594f9214620e440390472a32062c325820f10462292003c0fb026e001c4cf8c291896268c95f833f256e002405e832904062c04abb829b2a1e073a003c0fb026e0c6c11083890066001c656853d03723352003c137044200cc1c4831b01f6001c67e8cd319560d3449f4007800e04dc110838906360ca407d91b706de2d0c4ed89dd2a1e4adc1bf80ec86df0d341c4928306de154485b83731952507c1b68f0286e70e24a6d88e7208248c449f8401138e2ccc651436f927e2cba003c13704420c6c19480fb13d627b46598b57256e1d0c8628007001202f4076814d1c75088619480fb17be0ca4982813701f60ca418d8373070e0ddc1d3831b06521f44942834d06521d0c51480ed04422b94602855129b6239c8208a3d17f652dca7b8bf50a9e3002110c34d03120e1c1b78dd9036a2e8431391751f0e1c84321906704422e142ca8b8e86ef0ca49bf4373a6fe0d3415395851e820f141d28f0b04164a12153c2a717aa0dcc64442a786de48e20aec38502b907de0048203017a40c20e7c0ed0cb20ad413641b984160a9a0aec15d285104de19381b9026e072480a41b9826e0c9c194901714c504de19481cf026e1f4c34891db21621c8417887390e62487c90880ed0a8a036c05094550e16186c2859331037231b47e988e724ae1d043ae41b98c361ce406d83290a8a0c6c5a18b570a422e8a09bc31b0652073c28883770a8206e40e4813715962b248e68aa4826f04dc0dd81f68373072427b81b91551150618d83290a8215743b581d116862e844b0895d17460dc480786272212241c2a2854d114e20e439c8b7905ba06dc5ba8b2f07c62b922aed2ab16ad15065358a6914f629e44d68a7686ef073c28883290a8207241bb8ace8a830ddc5d345118652142eaa591f489ef4b4455443e186e23d020fbca8314c22a348e68a8a839f0c6c0e780fb09ee0ca41f0832926260ca48f5851113a603b4285855d065214448fa85d10dca47ac4e980ed0a164c641c28767069a06242cc826f249237340e4900f0b4e0dc44ae8b8f120a37641f190a3208222240128203208e53e4327842b03ee3b7a285cacf14ee249c5528923036a42dc5e28a890e4218ac2858abe8a230ca489144f7865203ec0e784f707c20ca42a085110abb0ca42ae82eb136e1d9c1a6822f0c4e3d1c8ba88e1286e190ca1f87210a1603b22aec1c916ad15061948aa914ee2b2455289231596154485b94db11ce41040da8a3d15122b1474390c28a172dd41f144f7870e4fda0e7c31b01f6073c1d28329258a08bc8fa92490712082c1ce83e1069a34045ab835119f90e761e28f0a839f03ec1ce832927ee4b1492481cf041613dc11791b71de113de1bd8920854f3bc445793591b323c647ac82a71d150e761ce80fb065213dc1d28f4f03320bcc75744f7845e0bcc8fa91b7258a49241058eef03323a7a1cec22f09ee)) (q (ReplayFast.packedGroup 6 0x3caa74635801e18d2330c00f2899194600791448c9f003c9ef464b801e28e231ec00f0e9518e600793c48c47003c9de461f801e232a308c00f229d174e00788a28ba3003c93d45cf801e18e22e6c00f2239172e00790a8829b003c0a645c5801e42722dfc00f20e916f600788c28ad3003c7e043c5801e3ef21c1c00f0ba5008e00780228703441441e8734847b001c3674225844a4cdc6c44225801e0894003850106a60ca45d38a53047a0e0c193884d036a302c1f18381195e4cb41e28eee8707001c28083530faa3d3a11ec22506360c9c6268329174e47ac66b90c501da1fb46ac800f06522e9c8c0862b00ce23b40da881d181608f415a8cae844b0ca40e68295272d076e11281db1ad108962de85690b7a16fc112800f0636114c07682b5064e0e0a2dfc1cd0b7b0ca42cacb85013206ec56f4569839a359a2a5caf916fa18a45824531800e1404196830719fd143e82591792509131e2df85cc89533d1c76a827f1ed9124e7b68f4705063962245c00f1be900769bb801c890f2264a854457825e38dc12488990e19110600392f50a011006007817f19e50ec600384410a010ebe29b852718dd0a0614d8280875b00145f2436f909e001c002887e86bf0d7ca5a8bf286a320ec6858d25095234e21a1d4e10cc22ad214bc00526790a4e6e08c531b39089e0028d0a844b06d45fd41db813206ec5ff41d39d523cfc40f8f5e821b1a4428040c5982e1402047c1e903ca115c90e8500802f0a4c00b40718b6e4a8a010c56f24d500761129395044e015445a919f08d204ba00bd19f0a01003e00781bb068600842ce83ad002e56ec390800f0b1a0264311850f03a60d444c989890e8254bc8f8897d093a1b6200bc00f0376003c04c8754801f188c9a28351068600842ce86230a1e29543a081d3000e1404038800f003a005c29889ed018a249c18383490ca210042a580fd2222023c08641d380420d440e9867d06420ebc03883b103a645bc8228487004219f42b441d383a6076c2e8891283b7172c00e826c83a7003c00e802114ae031c0e98595068644444e041d38042001c28087d306d500860108a0d098e00140e983af00e20ec48b79045090e042c0108351091625ea0e9c1d300420d442e585c50b7a1a6c0ed82970c7a00144fc8a1d13fa2844312866d0fba3eca14bc34306de01c20edc0210b2a28340ed80210fba1654007801d03a6031c2de85cb0d3628744fe8e7d1421074e0108a0d068621e40e940218686008443c82968043008400385010b9616f435192e514a228d41a98826852f00840038071001e0ebc00e8297018a23cc5234021801e008400e8017092602640dd898e852f0d0c03883ad0762172c2de82968927001c280834300e20eb400785cb003a16f41a985cf25ca03142cd84cb222a124c34e86f91e9d173e003834300e20eb41d885cb0b7a173c14bc59b052d173e04c80070a020d4c2e585bd0d4606ec413897e86a3293c04c8dea86870d441a180050c21131e0e8859486a328341a1c351000e140426380db14a20d4c52783430b9e16f439e85cb1f421f44525869d1f390d460038501098e036c5288353149e03b42ed8350898f00142638a4f01b62862263c005098e187c263864a8a9701c42e585c527ba2c6436d44c780e20eb400783b1003a17142de864f000e140429880c50132249c05786511f8e152c4f684c706924b8c31e8e688ca3001c28080af0132172c2de8a3513da0d2473687d314961a7c4294531800e01c400785cb00420ebc00e85bd002e23cc33e92e50d3e14c413d464f813228321b5c36b1e9d192e06d93448c47001450c8a0d0132187e190897a8c2302649c541d383a6375a300ce0f07f63d822ebc54725651656002891e8b1f09fc76e436ba9d6398214bd4fb08ea132434e42818502140213dc27b052e140214ccf4f1e4e09e47bc428d851a31d213ac29904ea14021b4c435106211ca1b3c367179232441b58c8c86cf0da41b38de286d32f841b48bda8a5f0de409345018b1e180462c85d716360014280852f0392165454d452f8bae14ba300c5d7013214ba2ebc0052b9d16a61be90368b2b0c9c49a458f800a3a322aec58b27b51506a6b87d88a7b40f40d388a28a43326c3388511800a3462286c005141d142e05c843724790ee61dc8f651eda1ba47b743b987721bb43758f7487730ee47b341ed83da382a283c0071c5513de13b8ea309e63c6a244cf5f1d5213cc7b8447d85063de2222c2771e310a7e7678ec3053e3afa168c37905a1110614090db233d109605282691fba160a176c281204a467a0b0c2ed02c10f867f4894e873f166ca63439d90222a5a1c1cccb19460d14620437f8d5212221bcc0f326a50dde3b291790f562d143558c88838307045c44373a93a01c4267849286df133c9ce43618b3a511a1a8c0db14a90bfe04c8b42852b0a545d342d9852a2e8215ec55121b90ac631381fd100a32ca153c4c706c105768fc8c7b038205720fbca8f03ed096e455826c84431bb47a34211854e2f741538c8f06f232ca107c2bb057a41ea0fec20b11e20dec58995a9120d07de40b8c0883af18447fe41cf8b7207f417f41c5838a109422041c594fa07145d2415d83ae2a2a09bc6d70f95001e193800681b3164c222400781b2057409b80070cfa073c4cf8c29189a268c6238c490652) (q (ReplayFast.packedGroup 6 0x9bc403482184de4b5222bc26f08ad0076137801c8b7709bc410450184de16ea263c26f098d121e1378486884b09bc212423984de08e215bc26f056d0f8613783e086c30d84280497fa90a1402176c26f05d925f6a808500839f073c28047ef8fde14024bdd3eb0a0125c68da8500847708ec280451d8a3a1402346c68d0a01001e00385008187030c280489984de22624b6d29f0a0125ae137915c8b0f161c28041e384de078a4b4c26f26c9099e1378266884f109c280496784de33c24b2c26f21d11db63b685008cf709bc33d471f8e3e14024b1c26f27dd006e137801a8cf309bc33c433384de0cca4b0c26f1ba5257e693850092bb09bc8a346fb84de1bea4adc26f20e521d61378874867309bc19c47518ea2140209ac1350a0125668d9850092a7567c28044498892140239dc73b0a011cb63968500867b0cf4280494da4aa14024a5c26f27a92526137904e928f09bca68494384de449a4a0c26f28091a1e3438500927f09bc6d8493d84de2dca45ac26f116924e61379058910f221c280493584de448216dc26f05b524ce1379268926309bc811492f84de3f9a496c26f267524ae13789f2924f478428049239c521402490d2f10a01247e9768500923b09bc97c491b84de29fa48cc26f1385244e13792d6922309bc832490f84de436a485c26f1f5d23fe1378f5291d309bc7f848dd84de2912465c26f139923161379424918709bc4f848bd84de441a02cc26f00b11b5e36b8500915f288428048ad9d4e1402455c26f22d5177e13785de914b444c28048a384de562a450c26f2a3522461379516911b09bc9f9487f84de5492134c26f04d121e6518850090df09bc895486da8c61402432c26f281d218e137922c819309bc064485d84de505231ec63d0a01188e311850090a709bc804484fa16214021aac26f06a9213613790d8909309bc969484584de2f3a420c26f233920fe1379128907b09bc878483b84de22b2419c26f20511a9613786a4904709bc7f4481d84de3f821e2c3c50a010a3e147850083f707ec280420384061402144c2890a011ade13786b685170a2c280426384c61402351c26f1f7d0986130850083f307e4280420784de081a132c26f04c91a0634085008d271a4c28046a184de1a8234ec26f0d45033613780cc84d709bc135429b8536140234bc6970a010a4614885008d3309bc34e40b7816e140205ec0bd0a010cb642e850085f31a6428040c1818214020b3c1670a0108961128b450636326a112c2f91046360464d80070a0229241a9881d17420a144db88331ac61a8442780b51cd620ec2e9866d07c60d5c19682251b0520ee01880391c3a05e475948339936208c6c0881d050a26dc5d081b514920b5c3368cfb1afe3a1c85b42d7887e057c16b482b86520a12411c81d104633ea413d3f30599208e5d092371936552c6c181891936001c2808349136e0c6c11e8b45273632a221ec583106210f2281c0070a02140c298481f800a207c1948bec903f026440ec3291935145e25283590a2e447a40dd587004520666d58db904e2368a40bc8510142005a408c4a908d23b82403d2f909aa5012402c2ef05e2140a2edc4f31d3516a69828627050915166f782771c0514f613c8f188a1f143c7b64531856203b20e9c2f1000e0bbc7f4850125fa03b40e98531040e16e42fa92d5056114c60e9800705de3fa497e80ed0a02002401d942505633d448e5828312e1074e00382ef1fd24bf429892db0636074c0088009040e3c0419485b70bea17bc3e985450456435413d809d035e0b2c0dc9305050a272428980db1eaa0ac449041d38a62001c1778fe903ca1df429e879b0fa609ec19482e5007643647f380cd0ba610fc0dc9305050a189c0e98f708a7b001c1778fe925fa03b42808a5d09ed14c600382ef1fd214041d28f0105e2002401d92fd0f3603b4a1284f79e4a3d4427b89708a27036cac2450f84f23c7a229c9a5067d0df605f85d286ef4aac891433f81322a52035c06b03e90c1e32e838285af361c6038d85047a0ca418d8cd3174632ac1938345067d08963b28377120a428c8208f11016633ea0afc1db01f60c6c16b815f044a0ca41838ae508a603b41be94b717e90df611282d702be0c1c1948ae5064e2eec2a887650c5652ac884430785ae057c1128329064e001c2808353036a2d0c580837d0b52143c0e580ed11ca1c848c0906716f1057e19380070a020b5c1a98225063608f43a083290bb603b4a5b815f060e2cbc60d8c89194218ac5e2415f82be30a216bc2250e820b5c11e8531064e32b4625831b19aa46dc289400f801e14f21b0c00f06c1059e00781668fff003c81e47ef801e55b23efc00f25610f8e00783e28f8b003ca49420d801e08320acc00f02b11a36007868c8f7b003c4dd47af801e46fa3d5c00f10dd0ad600782b48f4f003c773476d801e3fca38fc00f0e3d1d560078d6e8e97003c5cd473f801e2cb2395c00f0e551cee00794a48e5b003ca744727801e417a19ec00f06791c8e0078d768e2b003cada4615801e185237fc00f1d9105ce00781728ddb003c88143d1801e0f4236dc00f2add1b6600787c48daf003c89f41a5801e0692367c00f1b851afe00792748c5b003c31640e7801e039a357c00f29191aa600794708d3f003c885469b801e52e2348c00f210d19b600792b68cd3) (ReplayFast.packedGroup 6 0x5741758fc30d5e228a175c291002e0a7c3c88329000e1a84234875311fe4bcc175828482bb001c1488017053e1e4435084690ea621bc32a8967145623fc40c83011262115c45187ed1f864bcc175815c88af001c14887910d4211bc51592cd11450bae3758f2305d63d2a198ca2b1062252cab1878d08bd0bae1388ed8853f08cc17541c5845e4bcc14881c51af24ba481a8051140908ce1948291002e001c11982f7074a0c9c1988a2b28260b2451192f31ff6190c80388530e7e144c48881eb0522001c180878d12361a14376807729de0a7a198c3290fa21f4c1688007002e1f4c119831b05ee0a44280894105c508ce1d2829100720ca400388190602005c19382e7046628ac51880b92a72117c3c688bd14464bca119c31b064e0ca400b80070fa21be438387d30e064afc979823305a310fc3034233852224fc4a0894308ae0b4450291fb04664ba47658353066128c651586a1145b1e344a34a2b8f2a11c43504a29887e0ca4303433189ce0cc46814a238b520b220e2ca850389288692f87df0ba1287e06d8abe943b22443e54a1ba3ca141250cc1d31aa5277e4ef80991749285e45085829427148c293805c9423032c0034a0f819633d4238809f1f721e344a54a0d8bea00fc1034a038a02500a134c291000e2bfc8bb82ef09ed033e1348891019e09924ffc96728ad27f6050896493f711a40654949800e21941d8447d9e9e11f4730472f814a252221ac3c120ce28bc27e872f086a0e0a4fccc5b242e1afa1d1c1e7074527de2a390f88c2316e430849f5800a373a2ecc26b000d171e98880168b87171c2e1402b805617624f9c81d000d01560f38054860f07a4183405980b2001a148d21d052127c601d828f08de033238fc6970e3d27be1608d5c916709444594959800e256248dc4ef12350f3e1e79177231e0a020b3c6d702cd16d621485b493db00f467a49eba70e37ea4f3cdab1b7209e46e449e582ae0bda06ac00501a9278e13d892f002d170e2e185b72ae527860028d0e8dc71b8c43c43a3aa76015206ac3a301a927766d18db904fe372214dc1fb0535276e4ed8f6693af383c4eb8dfa93b709fc76949d784fe38224e8c8c5051511de17c847680ab027402a8022939b34ec4de8bee8c0f057c98243078c0e0c1a4e4c96d0ba5271604c8cbe9387026455a49bf908a04b24dec0991a75203604c91e88c8320344f344bb8bd61902252cb8314ea12ec2528d6a8eab1be48a987d88def1bdc381875486cf001c9a7435f86ce00141af49bb80aa4a424c7c4b51a151e3e632822c890300142408d2e86f30de40de43198e9e0c6239fc6070c1a0b3225ec73f156a12f4112473f897612e455b46d38132263a256c6e5000a12b235cc005186512b635c84ad1a290d4600283508297052c0114661810a14ba2dec4d5180514f632e826a8157026405541c39e8214f47ab41b38d7e0cca094c69f173e008a055c3690252070c05587dd0f1d02ae03f839101de07942cf80ab01820be40fd827b04c206cc39f40ab80fe1dc42cf86d303ca02ac33087a0815707942b484ed00fe1dc42cf839101de3f140f285af03fe244c055927d0045070e03f81292b96070c19741b38afe01fc1c880ef03ca06ca0e1d5b1025106ce56685d0825301fc1b481e502521b740d989bb0f7631fc2de86a3137a21140e185690c261d863b08f40937b21247448f41054a3c5a2dec07f0ee2167c0f282f9038616f405581b103ca080c34f45bd8b5e1b84a138011001206442c1852d0b79070e4b981c2937701fc0d9895f1e9e1a8e35191d08f1f26dc7a741b383661e3a0e1c1e506fa09ea0d9c3690fb904a603f84cb01e210cc47992650a6e070c3c787b30f7606cc2b88128936f0014671834d1a791e3e00289b71159070e21984cb24ca01fc2cf8771038604a60c8899e80ff001403f86e302521e3c4dbcce3069a3d3a2ddc5f50b751e3e03f88ad000a026403f86e319c61e3c3cd8eff05f126be12583328f1f026403f86e319c63bfc060894d0afa167c3c7873908f657043fc407f80fe26b619381d280ff0ca40d0807f05ad1b8e37189ad06d2074c3ea49ad864e1b8a4d2c69f03551d460948d2e8dc70da43ed46118b8210d4308436986d21b8c3a849a38b3e208c1038021279d02ae05c819101551b8e26b83690dc602e409646e389ae07941b486e30d3e04b424581ab14ba208c640448b89ae04b405c848a933b1f6438746e3807600d4095448ba42e54c21b4c48b06d211c426b8e350dc525c630c83828dc70da424584710d2617d426b83330261122e37183690b36135c245846d104652543fc448b89ae03a40f28995091522b600280991a791b8e07180e903ca22b4021899c86d303bc4d189a50016269c1b48971018210d4956827a86d3268c4d2800b134e063c27780f101de135c0f285af1046081c1b485b70bde1c3438986e30ba5269e2fa82070d25269626b81e501d21bb40718e1900451b8e3dd86e29347038c07481e503fe26724d0c7d906d5267e2d7925103ca008c376804308e92676011899585de0b944494993869233fa2ecc5d907f6180a385c6390e15263e0dd83ac93130eb40dd8510905706ec5f247e99a7a02643f442d990562b9c16c920a9057482c0d0882a904f209c11281291055209e0028225025247a21c5c38b0f4d09be1378826900f)))) (q (q (ReplayFast.packedGroup 6 0x61e04c898682a306240c3414b82a2052a437c09916812036406822490c302149274319871e0c6242cc5c50f951ae694d84b90759196e270865b09c514d600289cc863305c418c42978d7214d414b429b817a0a6a3f8cbb90fe201bc6b647f1977201bc4f08629000a2eda1bacb29169a0dd45b847c3814a027413a47818772209a3bdc82105010b0e15f82c30f911cfe84a934e84e707ac006801f13c901b61fd806c84d309a413946eb83ca07a400b46cf88d21a822f3ce731cde1b9c7384231848238da035ced11dae3bdc1fb82311dae3bdc2f3804900d5084e14082ed0426032a357c9db1e891a761ec91a08cc71e843ce86cf0fb5197601a942c873b0e7432e8ac300c22dfa32ec39d2a86019c14540f5832203d40d546558a72398a329c557211918ce2df86630b8a1f0a301c03b134514d604c8c328a27028406644498076152a13ecd911b7209f46d143bd8b8e0cd632e8653002d0a2e14591f714c10a2e04c8a7681370134011402f875200bc1de809b10b109de13b82f1051613a419a83d72b490cd6177853485170bc413b804309d245dc2fd85790a96112412682e510460cb41458dab1b660cd46dc444984ee010c2fd854b09d245dc22488230656144a224c277008617ec2a584e922ee07942bc832d0c66104412582e50c06269c224871307a21f62301c27709d245dc2bc832d0c660bbc02185fb0a96079430184e904ee45dc02185fb0a96144a301c4ef00f61f743f786028c6709dc27491770aee15ac790897d04ee010c2fd854b0fba3752145c28905163df219ac005066a33a213bc2ef04ed178e0028d1e8a3f36446dc82831b9109de178827688eb1c1498642779ba214d432a827707e20a4c6ce8dc10bc600bc43087f108ea279c0658a5d0216147c11780890242363499f8d9688eb001c6dc857909d215ac14787a11b921dfc23a451f83ca13bc294851f083e10741aa86328cab09dc985463380ee188a29acda11b2111d60028d3484ef14d42bb85290ad6147c23a847b0bea09dc4d7842284ef17d413b8dab09d618cc1038009118911d623a84690a6a13546b989e68c0f36ac13bcd9104ee36e229ac5770ad614d423d82f9000e11d426982ef0fba180e6d08d948a6b079427787ef0a6a176617793b28a6b001c28944758aee14a42b5851f08e611d420f841d06aa0a3a289c57b0af215dc296856b0e2e251426a8c5b035603a44cf444181da00145b3426988823b1c13e82688a03087444644578b9a244a220c27304ee09a61398e4b04e238e20fbc865118a02944c140db800e09a432c84410d3a17d406d84570d421f4438385010a2616840038bc103d221943bd88c5122600240528db907c604b40fb4513800e110435080db04d2196434e85f308ae1c1c2f881e9259621944628009014a0f8c09691f488af09a432c800708821a742fa80db25e90e161c280068883001c13486590882558c2f4930d01b63b841938457090f21d41c2c38510c9115e1948a22888309a432c85d900121a242a587d301b61102134c51301b6115c2fa854b05e20ca42438b7504d1121e003853501b6121c383836a890f115c00383270bea0ccc06d813101f6001c22b8327090e0ca42fa83331046036c2c28f450232317455f41f7800e0d4c0fb458586920dda2a5c007064e081a29ac0070d42144e06d89ad0521115e14880db800e036c01880cb12c624fc22b8507a9be0e942e9815c88af001c06d8963052b537c8fe40db800e22d406594df01b6141c44c832708ae17c434e86590caa194c18d822b052a4a0c3e885130f864afc06685250a6a38349b8803d083e121a14ac00701b6141c44c88b5064e140422b80cb127e537c2f8869d0cb2194c18d822b05e60ca48fe83a517ae05740e293c31c1a541c14a8afd16022bec9068af1182a200a22bc0db000e032ca6f84570072250c146947b23fa001a289d4df000e4a0c95f937112ad115e06d8507000e1404a6f894108ad08ce1fe860281b70c9c80d800729be20641808513019608cc09082db0d420ca445a80db12b600e42ce8a3103c5036e00392f30652071416c854b01b64c7451140db845620bc70680db1601144e42980068467001c16d8ffb000e1a8406585850a260e9ca6f8791025e483c0788ddd04651616a6f8007074a28da289c00729be032c0978943007a1084492901b0ea5115e18d92fa853f0e9492f41c5853e071474d81791bf50a7e14f938705a305e4752429f9d3a05e46fe41c584e249fa0aec007002e0a4414f879102ba1f440e282d1113210fc238846f27320bae30391f4838b005c0ae87030fa20a7c3c88007140628a4194832703890b4600b815d0fa20a7c3c882910e66115c168843f0db6057c17542d1802e001c1808819053e1e440ae82d106521f442f887210cca1a7441885850a261abc9be8bdf282e4c12357c31b2955144e00b829f0f22001c180881905a217c434e88310b0a0ca43908665260a152428987812141144e0ae81db8fa24e5a0e0c32903b6070222bc00701961ccc003801b0db50b46003801710320a4418085710b020b44498845708de4b348fa445794220a420e2c1c515010b4616880070522027c4a08192838335940e08bfc85a30ca40ae87d1002e0a7c3c882d085d7262c0dd8a4c82bb005c14f85f10f22001c40c82910602131c35089670662) (q (ReplayFast.packedGroup 6 0x16e441182ef056a0f1c601826a816b0e940128031064e036c00d86eb0ba602d2001c0df0006038205ac0ed000e258c21f81b901420ca498282c90b5212a4803826a80c31b9c7a58283114501664c68ff50506265a012c32701b6006c05a8281004a1bac0c5894907c600e417b80db016a006c14080a1000e22840c580db016a006c14080a112921bac1f18039000e207402c89dd1b96275c29e8821069e1724065815f0ae2084c19480071b960a044cd80610fa605746674061a832137c39080070fa21f4ca0c833908a616144ef855315820184635839c83a72494097418b865206e400d80b5000e275c11b818b02ba0a120c5d1f5046e006c06d80b5050202843e987d10b820094003930503163364175843f116a20cc17b872103a60c6c47d822b114e37fc3ac42378036036c05a877b000d074e1a9878282bb0cd480384a9046e3b5c3738ed8816b02d419383a501b6006c375800710460bc41778a1b056a4c2c1be8d72816b0e9406d801b000e0a4c19381d310460bc417780ed056a140c28285250aaa06e48fa856f024e04c4422864511ba1f2ca1c80b505d503b600382f103a624e4985815d065210fc07682eb03724c1466c87d10b521ca47d882848527036c00d8327053e001c41182f105de108414983c7056a468c6b942b58a62001a149c00705de0bc441184490526152a14fc007049a24e42f7882305e20bbc103829385620f24076427f850637ba132c26514022ef211ecf1d04f23d12110c2791d45084604e884101d2008a0c5c0070fa60b24339818a83b708847a241c186a6001a06dc01b04f6001c00b8939064e036c2878f4682bb112417783ca81b7006c13d80170076001c1d281c306360ca44b085b70dd6036c008809d045617441658a230422139c0ed40db84f6005c01d800706521bac4f180cd05ce10fc98282c91445006e003801b02ba03b419380db05220bbc41182f109ed036e06d8327074a0ca400d81c1000d05760ae80db0b360ca400d8007047a19644f9827f052623a44888811090e0c9c5114293800e006c13f8bc101b608f42cd84e90f1a244a13fc0db047a05742cd84e90652006c00383851aa647d43c685af122508f600d82910bea0ca411e91f504fe04c401a854a84ff036c00d8291065208f48fa815d0b3613a423184d5129e14944d69305050a0a442fa80071b26036c21f894b0b760bac4ff85810f96532c1c3862505ae03ec5fa423d80360a444d6801b052217d40038d9302ba036c2cd84e9129616ec2c087d507121f2c29282ef13b2152a0aec3290036036c3e887d30d160574148854b05e24a9a0aec0db087e0bac243800680370ca400d815d0526209a0aec15d0036406c06d8469047a001c3e78389098e537c13f8752852705742d7801b2036036c2348471000e1f543c6879106ee0a4c274941320ce0cdc498803900fe0ad43a9850719da294c6be89c685271e443c6815d01da0a4c14f94c2852716bc06d847108de08f41498fb9076201fc17b43b1800e24bc17b43778132057219bc5af08e211bc274941320c624c429188f282bb406ca6f815c85af062c07d8357000e56147fb90fc8037036c21f87d10fa60bac3e987d12036036c234823d000e06841d294df0ea609fc00d80fb05ad09fe1be83770b0a0ec401c8031038a09fc19b43b190821742164c7d10c5d019e05380090b060b2413b84e100cd0e161c2832714310e162fa870702620c9c19942e78cda01fa164c45b08c611ac9f08277230d0a2e7a084451ca508f6172802585d20092030c90d00c224520afc5b90b0618442cd873c804b009406d823d0b3613a4194800705160574164815f08de116c2318bc10b0647d49ad88a08593166c17385048517036c2cd80070516057c1c281af035a246434d8527079a418a145c0db0b360a441739412847b009411e828b20360572145c23d06520e9492f94c3004a036c0f5837d08de03b400385851ea109fe08e828a847b0ca401280db000e0a441d283270383231405289cb23ea04b42de812682bf16042ba857b00d715c44894067814244ca012c1eb05ce0c9c19483a50502019c11e827f004a174c01e8a1a804b001c4eb83a506360ca419380670216005c14080a10592057c06688b5004a00f45ba92fd0316269c321864520161f4435781c10ce601aa0afc329064e001c1649305002e0a04050843f0b3652dc428818b02be269c3e8864284ff0c9c19480170502028400380311186258c2e9843f0b3652dc98288510a0a057c94a8a23133d08f6076823d000e0ec4982872904fe33621d8c9a31eed09fe00b82810142001c40b859f019a00f476891cb1ea2268c13f85da847b08f41d84067802e0a04050800705da47d44cd803d143603b4033885113be472c7a8877f1345019e0038281002e02844b289d705da00f48fa80cb0ae2119c0d686af0a4e14dc08e841f0516019c50f49a793ae12a46bc82371dae1dfc76d49a39db609fc7a6499f8c8612a24c7c9bf0e19262e13686e1244d260e098936302590dd61ba9219191525c629484ed12e125f64ab908c92cf1eec9ac8f0c90eb1b2c99042ff90ea0bfa492c8450e1923fe25c898e917b34b464c8bf719c5228e3738e5c886b134c21a467d8d1e036a317c67d02bd10d62a98435078218bca7f48838c4a1534441489981322da243ac1d9260d) (ReplayFast.packedGroup 6 0x5c1a7878d0f220b5c1b881a3042a0a4440c8377059202fc22f801f02721bb40ab864328ae1afc10f860b02523ed20abc791017e007c3c681390dda24f4237868320ce0a4ca61807705ee0ebc3ed815725ce0cbc5c6819282af01dc80085cf048e0c741f4812907261c7209cc1a30272055a149c1a30cd205240abc91b05ed007e00f943728760a4ca5b832b02ad0b5e1488371069e005c3c68695042a167c23481a310321d4c16b934f141e1c5c0b289a9000a0d0a1bec43329e90dde1488469002d0dc6347801686db0fac36a436780360d3e8fe8214826f1dc419687310e6e1a3409b4055a4be079c02a85d0867f08cc9a7429383d60bda12fc1770b2623da119c0991c49085617c801683e7001450a41e18526160a0decf6b02033d8c1fb8e1081a71ddc81c40698b9a16fc3ec4047800a02644e28c7f06da49e2013c6e5005a1b2436380d30fa21bf4380804716ee3d1c0138e891c2e001403440279e9217547288f45161a012c7778e090232009c119404781a61eec38086fd0fa2011c36386c9005a1b947a4827b00763d1c7a285d502020e8c02587611dde26cc70441019e2e3d047a2822f1d120a9468b811304823bbc0f084ab09824aea069c0470d9200b40fc847d16ee0a62023c6c9005a011c00387d108fa4d3414c40478d8e1b2402380d3058e012c07fcf4f1dde382437e8fe481a71b240168f4f0e021eec7448f451e82034c77782a9022a345a069c6c90d823d047448f3526d6044c0088d17054a1b8478b40699386034a023cf4f0d8e1b04364802d0e021eec02382c700d24d343b0825e80d3012c0828119067d012e0268d5524c209ea023ce4d1c2e044c9a68f352b7e306460d84af1e8900b601683bd01fe3a247a58f49020200b407f804b1e9e1e9476685e105020d3c00b86e50c92011c3868d791c124ce45438809087e225c0f98f4707e217fc54e84dc808f1f44766870902263824050804700d230b46078a650e9e262a034c069042a2a4a025c02d00960404777902b0b8d012e07f87a50dca3d241b381bd1d12012c7a5436786723d3c37e83391e9e1c24140802d069e082407f87a50dca3d247668ff51e963d142f0839d087e111c9878f4286734ba47a342198502355461640ff80da00b40808281002e1f0c1b38c2d2ace35e2036c02d077a00b400b8f4902020a041a787c31d9a1b94136864700da1c349dc8bb5067101b63e18017005a09b43238f4902020a041a780ff06ce3b3410c81750dca01b419cc377087e3182036c6470b720a043d286e51e9211fc5da84c92772458c0f88809112e01b430286b280db387c7cc8f91009201b207fc02d002e040419c80fe86cf35543f18bb504d90ce61638eee843300b400b8101043206f407fceef1b3203fc494915284330a040808981005a0d3c0038f491d9a17840de8f4b1c123e9c10c421583b22a520dec3bd005b04043d28f49053a1b24375828106720df41b881bd074a0d9c4c08c2d1dde3b3437282151c3e37e43248605005a0e2435a4215800e01244dc880911763e9c10a43a585a61ed47a74367802e0afc19c837d0b02001c39f41bd8d92005c15d81010672001c1b3832f20f606f21b3c01705760df42c082b9194a0ce41b3437180720dc21bec6c906720df21cec6490c0a19dc46386b486fb001c14086eb06fa00e464a437d800e1c5c3758371050200c48c98c830f950dc60038c9486730a0400b80a10202277445091d30672320c36480a11142517c2d682d30f96149429c867928810ce6364801705020284450945f001604042d69591057e41fc3e585250672506413741018b5a0a041b886c9002e02841be82bb057e41fc080800b1142307c3e58525070e18dc19c873c870f24ac1294101802e0afc15d86eb0d92098c1c38253020200c486143878c6e18e442c4101802e0aec05086c90e1a094c08084c9249d0df61b880170d921e947a4837d05723d2c1c38e88871319044644387845e1b940258eee855b3e7c74a8f0b0097012c15643858dd61ed4385437d86e21bac364837d0e161f1a1bec7d106e21b241be87cb0b0206bc9a7437d8fa219520f9cecd1e8e07cc70443778bc24cd40f8437185020d3c0038336869f243c00b433786561c5a194c6c90e1d0c9e00d87d6805f13cc017431b802e0c2619a877a85d700144064249863e0922118c035046209042db820685cf1cbc09642d78602206449842c98142027c180881908bd0b0600d87dc856b1964410429f84ba4f82149c52b12e10a16347810d0076033404f867d04ba032c52e81e50d1209dc31d92210112136497b851b0bbe0f9c2e64269908a04ba11bc7dd23f903ee00380fb132503561a988ac8017005c14080cb123a002c050895d19ea0bdc01e823701aa32049a792290455035614080a112ca275c4ae82f7123a032c00584d304560c7418f80d4846f243c140400b85020bb400b80a10036002c01c82f7074e0c24115c2e30b9209aa109cfb912c906e60928713010a021ca2288da8317183c38d409b8062027404d415f92e606c41608fd482bb026411240ed90ca09a2064c465007a0322070c5f101bf196434c40db800a341a05ac1c7000a02644e28d3f06e249e2012c81d142d006e00380db004a02d44fe8327004a036c00d832901bd02d6193802501b6006c19480b501bf0a0400383330bf2))) (q (ReplayFast.packedGroup 6 0x11141a684e0803f001c00289bd0a0627143a184f3043e05743fa8007000a0554225821f04ce26f42a684f302ba18942d6843b13860d0c258815701ee007c0f49427035e15c42bd818f0322033c370849709364f5c63e83d90fde0ffc1d9891e835f1dc40d787bb28ea4f5a00fc00701ee0014279815d02aa112c13389bd043e10ec4e184b102ae0d0c28186250ee216b400f81fb0cca4654a3a84e327ae12642b685770a4614dc1f683eb0f424a447e18f391e2a0a8474b41fb800e0014279815d137a087c21d83430a0627143a1854d0c4a43ea00fc00701ee0014279815d02aa112c4de821f0876270c25881570686140c4e287430a9a18940c7819128de001c2bf8571043e153431290d50e421d5c47688d70de61a9c24b93d718fa0d9c00f8acd004503de003877109e600140ae89bd043e18940aa8503008e100c21d844b138612c40ab8343092a23b446b86f30d4e1bd433280f709fe07ec9568c9f1b8a0ee47aa81a70cb507ee37580f7002e09ec0fd80c70fbe167c277818f217913fe43f89e2892b001c0ae8495043d10ee00281550896140c279843b02ae001c10f815d137a189427f88ed11ae520a27fc007043e05744de84959096271221dc007000a26f428189c50e86087c279815d211e001c00284f302ba13840aa84ff075e23fc07884030896140c0238267137a27143a187710b5a087c47288e711de20d44389061092a22640ad87350606082416a843b0bae0f647128597104a07e4286887d093654f41368429114914363db86cd0da20ef4354871e89ff001c63389270156212400f443b800e03c4225821f0a9a18941d788ff0bae0ffc7988e25130a0ecc02f882509d21674853873912024bf4938843b1426053224ac32b0807001c00281550896140c0238267137a27143a1821f0a9a13cc0ae8625030e190c26f90b912ce270c47288ed11de20d443488d720c21cd41829483113214640ab8c6722220ebc2eb84951a5d05560038005137a140c4e28743043e1534279815d0c4a42fc0ab83db02aa0a5c85c854f11da226443495cb0806270a0aac007000a26f428189c50e86087c279815d0fea001c27990bf02aa00144e1821f02ae26f40ae8a5b065622620aac007043e001485f815707b613cc1a88391137a140c4e2874302ba1dc4ae580ef1132497c9fd815b0abe220c78986a707662bfc3e589550b3a149429c821b09fe055438a4503800e13cc5c68005137a087c0ae86250a060d440ab83db0d4e0e3c0b881b101a21faa281c007000a0c7c1c7817107922e5c4e142678ee2424c00384fb000a13cc281877109c216b410f815d0c4a14341b386ff21a20be4225826704ae3cea286c007259e3ea4283c0991309140e3b891c718d113ce00384f309f700144de40338f9a00ca279c099000e087c2a6951f09c241243e68e25260e14443168743259e001469789851f260d248ed810d109e1c8439882fb2a4e3f4c47384fb0eb9055e003815689cf001c44c44e1800e026493c44df800e0a5c0c39116804f1be401344dd849626d2264cf410f763d3a21dc0f1016e10ec7e844c78d5a129c5ce851511a2156c875884689871ebc004898a843f001410f422786560a5a10fc007044e087c92d4227800e089a25fc007205a454c3ee8755004d100e31484c308050a5e0028007052d12beae58158890f03bc09744718e061c141e3445f9e8a38241fb8f4288b70fec7344453a0de048413d444b800e026464c435b800e0d6a224c031006a0a02222c0071159087e003821e87d3001c6dc85af2856061c77741f7800e0a041488bc104fa0f9c03581f712261e543ec433986723bba0fbc1f70df221941c8915b0f950f9e00382910502196413e8bc1011e15bc067826b00124bd43c690c30fb10f8e38386ce879b1d4c97983fd13d50f2e1408821002d0f2600389c0878f3e4c71083f71f2d07b60038716826712840f6402f9e2e38247a3870d09b204847f78e891e860bc417282ef1e9a3cf47528133005d0e9e14083a704f50ec60028007076214441e3882a87630a0421f83b0878f0a041b483af0763112c13f929700350ebe00380990a210e9e0988355131d0e9600394cd097212fc6a543a3800e14843518f4886a3001c1a84337800e0cda1cec007065d0c86003832081c30bc497a829105021e440704389800e4d3a1b8c0070e721f741b58d5308f90d9e00381e503d2007a1a7c41f007a11e216bc0070d450a56003894484ff11341418f4284e7571410a427194820852110c82305de0bc415841a383463a920e0ce0f04f2380a0d1c2211d5503ee13f8e0e80373d9c7a282831cad001e00d81c1000e1bac23e8299104216e42e085c901f6068c98582159e9e163c7bc40fb81f63d3a0e0c01b000e070480d88c525ea00242fa854a8383006c003829506d503ee0e080fa83e7167c2e681a30e621e720d1c5cd0ad2434209cc367003f005c34a8371042a0b5c1a787910f1a007c148846908de02fc05c81390346419c210808700ee09cc01141a3842a0dc400b8695069e1e443c6829102720b5c234801f0712068c138894506561fc20d1c1f30dda24f41a84139834613bc09c833083e714340f98e2500de12fc5f1438988d21d4c1a8876f18cd0b26277818f066109c67ca8f3904e23b8a149c9bd0c4a087e04c8d0a82af001404c8d24803f) (q (ReplayFast.packedGroup 6 0xe143d88501143908ce0cf83a704370cdc0ff4219833e0a020ffc19f104607fc231828083ff208c0cf81ff040b2f04140827d08d507fe0ff819f1046001c1f3934e83ff07fc411819f052215cc2bc856f084a04b20ffc19f040a208c15b819f88da11bc0cf81ff1fd60864411821a843311bc10c85b9044717ec1e5421983fe11b42378feb033e086410dc8a1002d0866003846f03fe1bac2368feb033e11941b482190e261c3403487b30d8a22841cc835f0385086637588a10431083e003878b0fb107fe0ff8d7303fe208c2fd81e5033e11bc1078219800e18c40348298841f001c0ff88230bf607940cf846f08ca1c4c38680690f661b1418e832b072a070c45e81cd06e907fe237803d05d9067e237819f13ba07ee27482770ff1067e003845d08da09742c14197800e141a0a0d4331abd04ce003823281b3001c94d858d269e25140e780d9063e2f4c0fb8297033e050409984d90c36007c0cb94e5000e1364043855709422f9c1f28a3f083e053c01e896d068255c20cbc007128a4d3c0438557063e2f4ca6c929b0b1a25dc0a993b321de0254a72802309424f645f34141800e03640fb8297033e25142ab934f010e53644bb81cf05d63d3c35c820f030a0d4c0a08be902a64ecc31183408283001c4a2934f03fe4a6a06cc007128a089c003894501b244440fd818481b3001c10f801f0c56073c94d84b3269e251458b887301b22f9c0a0911905d6065c0cc84d11cce3e541df8f8c841f001c94d894522222c5c9a781cf06560a5c0ffc01f000e0c7c5e9853f1b4a227c45394db21720bac30d8132833f001c0ff929b0b1a067c00f4141800e2c5c6d2889f10ce2274438858d12f225d410f88732232363c0cb832b089e114414b842d085e19ac31489f707be0f740a08725003d067e0038945269e4a6c0e79111063e2f4c0cf82eb0d7220a20cfc007063e2f4c099861b29ca24d4250896d147e2f9a099c00709b2155c043831f045e22140cf91dd05de3fe40998be683ff001c4bb929b269e25140e78597030a0b0400f854903ee0a5c0fd8557010e1364a6c831f17a607fc5f384a1213e53944b6861b12f907fe00384d90a82425c1f2834f06e507ee003801f253625140e7821f0176227c453918121a507de0038fb483d7001c9aa41e9800e026469f41cf800e1b4c68c41ad800e1d6a0d4c087043d061600387e882df435405387370e6251520b5c3cd0842087a076c0070e261c343ec87bb0d920d8c0e140d38ada15f43cf40958aa602048a040759352087a016c007021a1b24a2e8c0d1df2193c91a80d30e9a15b48e3838304c618ca013d19b043d007e0038534801b0014003800d052e02540aa801f043e11144e280270b1607ec31594e50982129c25989c302ae494c1d7402783f6001c04a800d065e001c270801f136e11142cc8767043e153404a89c5001a0a5c31590b911ce41043c3866511c234bc3a187850e4205540b290c90aaa4b2c2b8859b1fde00b4ae5950d076e08645e8400d803e03dc003802707220d5c04a832b01da00340b7816b03521c5c264906f1fea07a41228265067900360fd832b004e0e441ab809502aa087c0068209047e0914123807502ce264414882650cb21a4c13680092351059e49b87071a9101d6003809502aa007c27083bd002e00b4140870d04aa04840d5818500da001422288990ece46b439a400d89c2009c1c880ed045e055437287a500b200340b38f49077a00b403a80e904a6088c156405983ca07e40ff820105ca0bc4126825707a201644328f1680b31c3402c95bf08a6210413d40599b52242c02c4167843e07ec2a6832b004e0e441ab809502aa007c27085ad001a1bac1de8017005a0a0412a80a1121e248c31184ef031e096c2d0814d11260b5419d8843114e01b43a1875f0c3636d4129406d800e0bfc4e2400d804e0e440768155043e01b40e78693035a00340f483d302ce11c495441ad82aa009c1c8832b01da01b434086930dee094c0b3826d18b637da0b3d5bf1aa20a42036c27310ca1c0cadf83870521009e117809502aa007c2d6802703d61b2492f81ad244a15ec2c087cb0e921d3417181f705a6255416680f9056607fc0b3806b00d907de36481ad0b021f2c3a687490a4a1f1c2b8922524be08fc10d81670e2a07dc940803905ee500ca0c83ca83d7001c04a80471e8103b6002844a804f001c04a815509c214dc29c816f041e011c7c5832b004e1f2c133877903d607940f486eb1efe03b43818f2c804f087c35d87010df21bf40138f850b8e3e1c1b483f51fde3e0a133c32b0f961de431c8f8701da080411f86190b7d03b610f85c70e0e3e141fa83fd1f0638544c895b922aa03b4491420f82d605bc29c853702aa007c10f86c9244a47643e587790eee18e494c85bf0402083c004816704de07dc13583cb048a0f8c1e6416782ce1b5c311802c841f1b240b5816f0566008c82e8261014207da04ac31d000e0a5c00f80f70e9e0e3c0b882a1041e30b418f838d012a300c4c58291023e06c2107c2a104ce4ee4306950b002e083c2e34267800e0a8414b826709c2007c07b874f071e05c46bc8051144e0c2c449838d09863e02150cb5305410c669dc89030c1a17bc1c142a185ca0c62133c21f03f618ac18e829683f7001c27d41af8d8e56ca0aac155003e0d6a0aac01f01ef) (ReplayFast.packedGroup 6 0x14e90b80b7024a00c4311869f00ee014c0d593f106a111b614680cd14561a8418088190f1a3ee21bbc03100060ddc09280871322087c321846a87ff0034131437782fa297417f838917a23a24ac7811520360ddc7a2417d8006297414b817d1256354417c82c082fb05f46bc41e79e8a0474704404d94ba013414b817d8d0a30b2026ca5d02f9000e52e87030006013408f817d9af20a5a026c003013a1c0c52e82ff07fe04746dc8dbd1c1200c44c0804d0fc6155c14b833903ce05f4a208c1d0e4645b418843ff8e0e3d12001c6f90e061c1c7a28f4720363a2408a82ff1e9612143728f1720de193446687f307fe000a235cf451e8e0fd47a1416788e2059a230c6e71e8d11767008f0507f63c2222cc4211a92087a217d21710350ffe037801e838f071c0fd92de87b3189c1134387818607e409f8c7100f10bfe1c4800507fd009e24e84b5004d0b8e1ec82ed05c6131417f4363800a0b3212bc2eb030a547c12b405980b202641a5c31f05290166175803300b2095e824832101b101660c28033052a0bac2c5806f0446036426b825700b2227c10f8349914e460411340338066003212bc54926461274037858b05d60a5402c821f264e0b3436394f723720f9c1b1892310fe086c0ff825706923ca202cc06f04461d0c18c843f0aae021c3d18953070e10bc02e8421083e55d490a403389c20bac002845901321174044863b0722112c1f6813306ae12bc133801f006620dc39a8209026a094c16b8058806704cc25792210766062422590a31fa6334457f8033084e0d2c222445d826612bc1ce445985d602641e685d3095e25b41ce8ddf107d0646190801e82e71d3c1c7837902e602ac8b48581032240b44c5813905810c3e187839c821f3984447810f1d1d0946128839c867f18ac2874007800e0cfa06ac00701a9011e003804685d7001c175435f800e0d7a149c007052502d600380b4846f001c11b429f800e0a7a228c00711fd036e00380da889f001c35c443b800e22f20a8c00702a1061e0038186885f001c240442d800e2622212c0070bc50b0e00382c2880f001c3314403800e1f9a1ffc00713850fb600389c487d7001c3a843e7800e27d21efc00724f10eb600383ac87bb001c94d40ab800e02aa1ecc00709790f4e00384ac832b001c0ca43d1800e26da1e6c0071c490efe0038510876f001c29040c3800e030a1d3c00718fd0e6e00393068733001c96c4397800e2fc20e3c007038d0d960038364872b001c7d54393800e261a1c6c00710e50e1e0038950870b001c3e44379800e2e321bac0071fd90d8e003836286e7001c9b3406f800e01ba12ec00704b90d3e00393928687001c7eb433d800e30ca19dc00714150cbe0038a068633001c4bb430b800e282217fc0071a350bb60038d1885c7001c55742cd800e2f9a156c0071a490a860038d2e84df001c69e4267800e2da2132c0071675098e00387da849f001c1cc4245800e0e52121c007192508ce0038bea8447001c5e9421d800e2fa210dc00717b508660038bf2841f001c56d4205800e0e6a0ffc007072507ee003839683a7001c69f41c3800e32fa076c2cf04860c62067c1e703ca01e67068253052d01a63a087290b221d949cf914a80bb001c03c868f08de017403485810aea15ec03589a080f3001c02e80690b0201e4653828109a617ec02183d5214e1f6423e407980d215d42bd857108ca058400b81c300f203b40fd870d052a033c1e585c12aba121a076c16100d2017423281c300f203b42b88581007a1a4400b81ff03a64b7c003831f038d07fe2b3892c83f7005c04f853c83a7001c00b85810afe15d42bd857113de0e5c38683cb0b820c3c2034079800e01a40e18161013e119401e80ed00ba16042b88079128a122c0d385d280f3001c00b803d0d2202140e9812f0c762114ab2899d0e56155440b804100f1070e034809f13d90586034803d02c20da40038fb51045067e00387d882c3027c67a405da09201a42ba857b0ae203b402e882302c20a0400b8465013e1adc2e086bb0e1a55749dc83c12832002c0678007052e16048249481032a30b419793910ace525a0b0c0ed00ba208c034846f0cfe1adc14840ed8dd611bc047405d80ba19fc35d9459001a07da02ec05d0d16088a02ec0690d6e01741b5846f0531017603486b72092067c232846f00ba1bf436487bb03860c74003804701d9017600380690d6e067c2378017013e119401e85c50b0215c438694590f96093c12186310ff20e0c39994a10ed2384c86481610046148c293805d034e0de480c419f84f60a4437b86f908c601a42b882ef135e08fc17282f120e21b6ca6a821920d21fe2034c007033e07fc10785f30cfe1a3c10d86f9011e08140fd80690fb21ed410e828b0b860c740238362843b1ed43d888650f562232102c007033e083c10d808f0df21a3c33f85f303fe081490e80690fb2219410e87b51119086e107821b046607ee00381fb04ba11aa119c21b033e081210dc20f1482001c107868f0be6118c0ff819f03ca086c1199505049e18e44d0812b014a2282119c00703ca09144df89a084335354801420f800e07fc0cf821903f6097411984d308c211642c1820f08f9096e39c879a848b1efc36c420f8ff217ec384870104f6001c0f28069048a083c448821d29aa0bbc83442458cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x94c7f7802a800f02dc0248253000d012604d82ff1a6202dc01d87071e921c043728e091e8e3bbc7a5805b28ee25ac78b82a3009101ae704806b1e8d02de04d8707050202dc17f8e090227045c72840498c92175402481df042e20543d288a90cea067a05bc6e50216135c26c8fef043e00ae22e8e091e8e00ac7a1409b813602dc09840ff814a2312076cbc10b05039e7a38eef1e2e3d2c30b8e50816f116405b805d018102de097800304a6116401e809d019a07e204dc45905fe044c08c809b255e116408c8113013a27c47a486e5087e01741448e091e8e3bbc7a28d751e2d026e12982ff0006046202bc2f108a9013e140942f0521012e0938bcb05fd00be7a286e91e95003e00282428007001c017804f00061bac14b811d0096003c08f812500e600741f380571e961bf49b58339269a56fa02bc6a70e1a4d2c7fa401d82ca10ba007c04b000e0a5c08e80030dd600bc027809b269a003c00e801302c641e402b80c122ee1164090870108a610bc1f340579046250426b8458803b001c14b811d0006013c04d800f05e2012c9a686eb005e015c41182ef063e4b2c22c90ef1ea2007400f8121041a01bc58b4057800e0a5c08e8003009e003c375802f016e03fc26c8652801f012c001804f000e0a5c04d934d023a1bac0178709109a255c09780c101da003c01180e700ae007c0378363022a155ca9a93b6822b0eb410f886d23622c5c2aa880481db41e40a49177003e0c7c03782f1132a03640ff83a1162d026e076801680970a5c003804f0006026c00b804b01db35e438483168097012c003800301820a5c375802f009e047c09280871622087c00f806f0c56031c1d68f9510ea127c1b140c7810e087c3758b1100de0eb437e861b04920b4c18f81fb0f9a0e5c1ee80d90b1612cca7290568137001c02580c1052e047400186eb005e013c144809b0e121bf4588876d003e01bc063811f010e03b2063c3ad1eb6536483c836302520f3c58b91b1043d026e025800701820a5c08e80030dd600bc027809b018e136407fc0ff043d031e3b6845920f245da04dc04f000e000c43a82970dd600bc09280871622087c00f806f0c560d8c1ee84a71f29012e003802f00962134411809b024a021c235821e8137001c14b811d0096081c2db8823109a00bc027845902421c0426b831f116a4c2c9c6404b800e0a5c08e804f0006005c05080cd09ae012c18b804f00060a5c003811d002e028406684d700961bf402e8c81005e1bac4ee8dcb12d2047c04d82d30b96058c0c0840124020c541f7409b8c1a556c1f7404b802e0ce433d870c800f00bc1c481650b5e001c0188297009e000c3758051249e031c04d8e470fc6497c2ab84d3022a3d1c37e9201081a1054808874b00961ee4391819f0e32459a08ac7e309a61bac04d861b0e1a0b1c4ca8338818f059414b82ff085e01ec10f80c70e1203fe7a380e98c56007a063cf45022a3a22003c29705fe00bc0278007007a00e406381650711031e4d4821f00ca007c3158e1b00ab1c2422f400785fe00bc0278389000e059402880c705b2015438481e680ab013c14b80031af2015407f870d00b7119402d4055858a0152028c011013a10ba017c1ed009e000c14b86eb023a00bc05b805101d2048426c8295001a0bc434f826d035503a60288297023a00bc00186eb061e04bc14a80e9132a188a187c297023a00bc05b80030dd60c3c34f8294861f01444c08297023a000c3758343052a26040d5800d05e209b686a819e80a3013c028870904d9014614b811d005e02dc00186eb1af20ce414a898100a21a7c217426d8006005c14b811d005e02dc375831704da187c128426d852e000c375811d005e005c18b8981016e0d0c9dc829504da56c4128404d8dd6260414a85d1061e01321a1c077066310bc14a4317985a559c097411d809e000c224803b1af230b400b87092ace5562017c003023a0c5c45a86eb009e03344a180a1002e279c426825d052a10bc29385370a720cc40928701005d0cc64ab841d119d0c5e411803d046f144c00b411d809e000c0f680c1017202fc26b829500ba32041b482970dd6005c34f81ab12562374616405b9c123d0c08e8f4509a61c2410f83fb1e8d013e02d804f000607b41c4800702ca08dc16c809d200e190c131835b0aae1dc40c1803912ba3edc861832d05e2171a16ccd3105fd08de0b28031046e10bc03d83fe846f00c404e809b1c8e1f8c92f840d08360d0c3a5405b809e0bfc24081c905b206dc40f404f852e0bac238805b009e0bac14b8003286e401c00f864300de098c1ad8771046e1e84390932b0bd6407c2e2860d070a0d5c8ea80d9018213543018c2c846f01bc2cf817d800a0362094c5570529016e0278643010e0a52027d4370c86013c018811f010e01dc02d842e809f50dc027803b109a18fc55080b70c162654094404f852e000c027852704c60d6c616860d16a6407c86790d50355013e027816500b705c41ce404f852e36e449d8003002e30b4ab3804f03620c5c3dc8608809f16bcaaf81712b62016a026c11f242e00c42d780b70c461a7c6b0804e8007000c026406b87f63d0a001c37703da000c0be8db91b7a12140608a5d0bd20cc42c0806b027208da242c2eb09030a5c238cf470c4e007a0beca5d000600c4236837702fa04947a282950266) (ReplayFast.packedGroup 6 0x1bac01289d70892258c461892b12ca019402a8c8106361c344d28295010e02149dc83ca80cb0a0401289d7002e230c175806506120ee2032c281004a275c00b88c30d5e24ac4b181070502005c01289d71186258c6408281002e00944eb896313ba0194036859f10b9041e20a835106fa041a012c05f000200940ca410b833e09ca032c2c1042901760dd80d8804b017c00b828101421bac487853d004a019402e80cb019a00f4768810b0d5e1c3438783f70f9a087c0e3863b16220e72085c05f0502005c050805d019a00f476880cb004a136410f83fb09521c2410a405d80be005c01283cb0b8216e440e89dd0dd6097402e81f30c2232047688a2f0e12087c1fd84a880cb017c00b8025103a0f2c4ee86eb04ba0c7414b810b00ba18446408a2f09ae087c03282fe82170c7c14080cb002e243cad88294804b0094036c263042900961e585c90b8216e41408017121e028445086eb0f8a00940858833128208ac17b4025842a0f2c2dc85c90b820a0400b890f0dd61f1400f80a10a7a22844ee825d0f26009408e861b200e327c08f833700020b5c097849d100e064c2c684af29ca01b208fc2bb057e0cac14a895503d904761e585b90b9217041408017121e1bac3e280a10a7a01e441d82b90f9614e400b8281014206c414a95392325046629482772745045e6ee82e681b70fc406d411587fa0fd471182791c0d044e02c801e81ff0d4c1cb40e981d2087a070c5370a4e208c1aa841c80ab017443c40498c023db2014c00506c9002e08b82fe800301240008029007a11bc2f983d7019624fc066809f014600e4005895680731a8416d85cd053d002e005800080530124000802900aa3d3c01c81e5007617d412e806b03ee000a035ca2b0592084409784690d9e22d4066878d207e10ba01cc049000201547a7800300d61e44070845908d22504431846d00720c7497d40e7861a06c2070c0010092406c00080551e9e01ac3c68049145600a440c830102720b6c49981c528ae007c0378005005e424406c40c987a60efc25180af800a0ab2035c05506b5018e01d89570199015601480010092059c10f84d9210a0154910845917ae09c2014c2ff03ce00044fd804880171c1c7a7400180020bfc6988049001600ec00088408017005c024800b0d4a3d2c057800101923d0c76680a11e922574752802900d612a46bc880b136100a600080490cf2002c4eb8dcb13ba02bc17f860d005208bc03285332722087c189840a8053002c1238296801701240578001002e03247a180a113ae0bfc6168029043e018c03583fb07f20fcc065895d052e119c00f800b01c2172441040e19dde005c2f583071e9618147a486491e860ea476685e103ba36dc6dd8c8505d20cac18e8809000a3cf444a82650e8a0bf48d0400b801614147a8817680530fc46168f491d9a17844eb8029009202bc000801701923d0c065843f0776217c40781f4815f00040f382fe805f139c107402b8b9a042a000cf49000200ac17581db005e09a4073804880570004024802b00ba02bc1e3827100aa087a057c001005601740248003244202ba015c001009200ac070870f0e1a18ec00140e181c2005c000826881c300ac000804900aa20fc411405588b2488442640018002135c26c802b809200ac02a809b84e24c2c14c402b807a3fbc11b400181360bac01580491e9e000c117823f0001026e024809b1e920bac33880e101fe026c26a8f4f07fe0a5207fc0cd0142039e49c801681c3012401d80bf0072275c1688594813701240908f490dd6026c26a8557116a2504175801f0ce201bc1d6801d00721c9a04dc049043e026c070846500d5038604d821f05d600ac7f7806a8137012404d80e1002d00ae00b8f49009235e401586a500023d3a070cc9f104102be22f821e813724e40244055843e0154035821e8093012404d8f491c1202bc073821f022611f407094a307621c2422d8e6481c3026c0578f4905d619bc07f8cb701c2042c08a800504dd045604d8f490cde11140dd83968217167c3d040ff81363d2402482eb0ce2044c07384db076e012c078810a81cf0124098804909b20bac04d8f490ce2012426a828104f6039c5c1804b108a00ac12680fe821706ec1d640ff8136088414040e781363d24338866f0092136426a80af0502154c1b89271084902be04d8f4904f60124057811309b2103c175802b108a012a057c09b05023fbc3fc859b00ba012407090c9052a003403f409b81360a4408980e71b4e039c10f80af00d5039e025809b1b26044c02484d9052217d426a95630c0e1a8407f88311e9e0b6c37d83f1015e042c70480e7022a0464131411585220a5411f831f219d02be089809b052201243828115015e1704126863e823303bc0d395b3008e0a2a08ac1130e0a026c4f48290822704c402440ff8f2a3d3a05bc25d122502be2f4870509aa558a04dc0ff0095016e2cf88a10f41012617f804902260bfa024c0af1be1003e269821e800f1dc43d04001800e0bac6dc8dbd000e04840018253009200ec0008f4907c611a45158a2c80033d1c70480070242000c1298049021619c4015800f08ca02ac14a8f4302ea0002007c00304a6048498595bf001e0dd4165404985120a3c7a48f471dde3c5c3f08e88805711847a540078dca026c05b80070216135c26c8003043e)) (q (ReplayFast.packedGroup 6 0x1442fa829500ca012c084808a80c7018402a85f500c6026c0568089066502b600080a581320b5a04dc5f508f20a54045c32b040d018e01a806100aa17d410f8fef0136022c383930d052a019400094bd0a8a0fec031409b80aa17d4047808b0e0e558c98684db0cae03c430a83330095022e432836a806b018402a85f5011e002c098812d022e00d4199808900ca364c1b58607052a1e3407880e30ba600340d3807f0879018e2fa930d2ac6327ca65406180c201542fa806306d60a543c8911100ca04c438381f7141a208c27b817680cb0214199406380aa17d404788c5001200644d7852e80c301542fa808f001616bc07795b1025a012c1188355006a0ccc86189f900fe14b429b85390df6186422b82ce80ab09f45e082810522002c489878d03c501460aa807e809300ec12e8946807f0014171401b80c63d0a005c59f0016018401f808b0ada012413d849d131e04b400d82ea809301842cf800b00aa16748bb803f0092112404581e5093a0334032821f0112021c0708051052901962cf806101360154985800b0b3a45dc01f8049003e092c14b833f0005012624e80010842087c032930b022a143a01fc08b00c216742cf805522ee002c1aa803f043e0124032c00100c60fdc07d40639caa0a0c7b0404986aa1274031403f80aa022c2ce859f22ee002c2b6803f24420bac00f80c920da019201fc05506aa00042f780610b3a167c8bb800b109a081c23e803f0f260ac40248b831caa111c72d408b80c216742cf80550016127417f80cb01160d5408d408b85fe029410f80cb093a45dc0f685570842107404583e504421292030c59d0b3e0154005856d0f2a1e5c03082ff0196029410f82ff22ee12741b5930d015a1c447ef863b141a275425240ad86d6211408740a5898212dc1df406180aa1e540058061015a092c1b5849d025602944e840ad80aa1e5403085f51bd20daa030c0550bea1e542ce859f22ee002c2b6803b14ba250c0308285043e092c0804061893a0bac45584970191015601287951481009e10f83a5096a0efa00dc0c9108a03c4013842c80170524056815f050216742cf814902be006c056857108fa002c0b1879308920d5420182eb024602b413d917703ca124c0b7827f00c210b45c1805517a24bbc158416f83363d220b1c14903360002024c283033a3aaa005c149015a057c23e859d0b3e45dc00d8709003e058c000828301f601240054163815a100c26c83b1043e4e84315824b052d057e0a480ad0f2a058c0af816da5ea17d44d741638f2a0524056859d0b3e45dc97a415f82921e5405692f502921e5400d80ad0b3e3d8c0af847506d5057e0a48795003602b42cf836b1c223dcc98683fb0017087c26c800a803705b40a480ad003505262cf80050292057c0b1813d000a05240af816302db1e547b541638b3e032c2ce8571024a04845e881ab12b6139c0b1879520360f5c7b191fd032e24e493341638002167c012930b038205e40d1413d8d5e4c2c09e415f8292167c0658005003e01bc06c414982be167c2ce8005050245dc72a814905d6058c7a482d702cf026402e41638ce2073a0a4c01f0b3a05240af801b09b200142cf819700de0e320afc1490b3a167c3ca8e7906d64bd423a9177261a17d473d8e7509b2087c1fd89af1be50526730859d0b3e1e543c9828103da397c8bb81491caa05d40a341498f2a396a0a3c2e505de393c0a38e2c827b08f47b3413b800a21bc150405d800a0172094c0050309049e12b801e823f39647b6844d1ebd04761af824f25c1041e0f58398818f155c10f40bb800a044a049c291002e0f143c88a2b080d01b623691fc80a70014111404d800a00ba00ec263001a1ee42054013804a0a0406080bd002e028437581251aa20074009804d052a1a7c2178077001a098c7b5404d80260a0401280c11aa21bac029801d0529004e00e8281004a005c05080bd0dd601b40128281018200746a8801701421bac00980db0d7d004e00e8281024a1c3c1a780250182031c30d8d51002e028402f80bd0dd6024c083801300ee4a2c05d878b214e15640264107850203046a886eb0c46036e90b82948127007c1a7861b0182354409280bd04ba036c311809309de485c2068fc908360eb41ee836304a2162425091ef0c3e532206dc34f00be004c03b928b017643544d282948177007c10f854d033e00341d683dd06c60e5c05d80db177d031e00e8281004a049400b80a1017a1bac386806d852a015634f815e803b0a0401280c11aa2049400b80a1017a1bac12e88610e7601cc0438163003a0a5c2778149003e031c0b68055261e44bca9f9163213615542dc94410b8e273c032871300da1c32063c0170502028401280c11aa20494375873b003e05242778861052e02f4039801d02c6021c12e813b05ee060418f84bb2882273c03281b90e1a1b840b7806d8d92067a032c2eb00de113a02ac0170502028401280c11aa20494375873b003e218414b80bd00e60074043816d00aa0bac321806f0772113c65a89ce80ab0a0401280c11aa2005c05081250dd61cec0a4813d05c205b412e80550e261c3419a86e128aa1b1436485fd0d52067a02ac01f050203046a8801701420494375873b09de021c43093b90b8e015438794450652062c36583ee80ab0a046a88125018d009600b82810142) (q (ReplayFast.packedGroup 6 0x3c489a944b0afe015c7dd8431057a1c8430d82970112018c82983752259018e0f7806187a20d6a02bc0050069005e01d801f0132001401b86f30c4e0a5c00b805700c21e6c3908fbb0656139a030c6e506de0f447a4405b801a04cc0ac4017802e015e33286f0802f1b9416086f30de2001401d8099004e1dc485382a1003e189c14b800903f2188430e861b075e003419d832f006e1b94333805104ce3eec39087250f4222542b6880903e207b4044813520da005c2098ed880a30f6400f4027806e007c3a1803b01321b9400281e904c623c435589071212229c46b805100ae087c01382930a9a1bbc3ab866506de1c843cd4057800a00ec01b81e911e2241c41c88a7003e07f414b837b06561b94131801f0132001413387350862082430d81ed00ab02247a780a50269014601b803b000a07a44788907114e24147e9801f03fa0a5c04c80510656099c7dd872120ce0fac8568cd1025207b41d980091241014601b803b000a07a44788907114e007c3a1908f043d01360e482668077064401d404986a6000201ec7210e5204a4003c0090b3e0be4003403b852a0f7400f854902fa163401b803b093a16c444f88a7071213544cc821e807700dc1ee858d02fa007c01d8389010a00e406081308073002401c403b8e860f743728297221e2c2c1c4821f06c600ec04393dd0aae0f94471841f0bda22c201dc4cb09aa0d8c263821e807303fc0004037800a0e6c1f681bb00a500a60e482fe803300242e68018803745dc02185fb25ee015a00cc3c50f410056014882680271c343c040118b5a1d3429d400b8016004488891768023002c01b80110bee444446f40118016004c756817f2135002e008800b002700dc00480130a390046005930f006e002434b8ead2b724bdc208840903da0044044839c802320bc2a9825d09d20024086831d06220a5c008807705d600540a68049139d005618e829705d60e544e784b90799004600488d9011a005431e400b806e17ec97b805722ed002601e800900320a0400585fb135d002e004801904f6002c008881d08f5004601e800900320a044d78009003209ec00582810bf21e84450801b007a00441008e3302ea00e420181471cb500e672f8f4d05063dda00cc019014200f40088964803300f400484490022005c00c80cb19ea058421b8a2f0121006600489e7003200f4008800b06e600e43b882128073098c00cc0090f36002c3cf877505e20f2a004c03d007205b4026865904d6029c0048865103a00ec01c808f007a0044005878d00a217d410380b704ba006429584eb0d1e0db4033405184fa03b200cc0a70012081c120825d0031013601c82910bea26bc01e403b807200f41aa8291178209f42f4808f0022002c15b8913001222cc2e64039807a00444fe803d007200ea01ec001014a00441c4403b8022032a00cc5f50cb24c3405486f903c10046008803d002e0bbc00c403597a2139a00cc019002200f401a81250346066400040358032004401e8017007600d4066809f128622d44a086eb12ae04f402482eb003e01bc026821f00a21ffc21684b307b9014600b803b019a092c601404d907e20f407083308093009c9ec80c8807b004400c80352616009201ac011003202e40128049003200f426b82eb09aa087c0088025006a000400f86251272143a01ec0350022009400c80bf0dd604bc301803d042207da01ec011004a0064301832b00790126178805a807b00440128995052900d60088025003202e437581251256180c35f808501b5004600c80350172231401a8019002200e652f8138806b00640088031019a0a3452f800b060220647dc878d23f9004600c8035056a004201ac367127d004600c80351322004401c868f019a00ec13887030e0e05aa01cc019006a264410f803908d206f401a821f05d600e409c801f0c4a006405f800b04ba1a544c8879100d60bbc00f806f28262c5c49c848880730bac00880350002006406682db0076087c00f94570c4a46f2008c019001202e4008806d003202e40088957013e0274051800b14ba17d412e94ed0df60464418401192ae006404e80b90012004401a8991043e002c383801f23fa3d8c0378039007a2c5c1da842c807b006405c8005032d00e640093990a4e0cc201ac019006a11bc1eb803d0be624fc06680a3013e255c26c8038806b006415a8035003201243ba87730f1a47f40f285cf14b9012601a80191272002c00c8301103247f409c89330e06071402481a121220132024c1f710a500d60058019019e1084933812108d2136445a82db006a3774028804900f208a411680e703ed01462c087710b9a06ac2fa811c806b0064210846909b20b6c93380cf203600d43c685cd0bea47f201ac01908d2136416d8863001600d4024c277009100d600c84d90242033c0058301103247f44a3893313520a540d883910125006601a827b0a3e015400580510b5e00643d085f900c220742c14061811e029c0c788cb0366012a00cc051006a11f413d8055011e002c2c08771112222843c5834700fe232c008801918b604b402585272666253c97782b1088201843de84dc80c30e8c0ec83ea80a300d413d8055011e002c14a805105e21e844508009003214bc3308355010e0a5c074849280a3002c44882f10f4100d602a8061006a018c34784d50996) (ReplayFast.packedGroup 6 0x41a005c011000a00940058025002f02641c4400b803e01640c8803b0e8600942c68099003a002c00b92130732200c8a183ad043e021c01c8952804b064401d800b002e0a74002830b07ba009c0e9837b004a241c48488a7105a00a414b8a6f05fe007c8c08159043d009e00b832b03220f74008803305fe001400b801d007600dc1d780b10016035c23f829d0726009c3e695bd1c8a3184742402783220f74008803305fe0a740028393002e007401d8037075e02c4005847f01ae00342ab801f0b5e04a401382a109d250ac1e88e8318c238fa013c743004d00de002801f0e86003482493e302520a84013c9d307bd009635895c6803b0044175400b80220bac013821f006e00940c8801720aa0a5c2ab829d000a00ec105800b040a484c6f3819f00120e2449380d88017005c82a82970416001409981e9034a1d1c1bd82ff003a002c00f401da7ba007435387f68017005c82a8297000a04cc0d282ff03d2059404c820b07ca13345da85ab0aae0a741d780b1008e002c31a8c0f09da318c02695551c79002e2b2800b23b90136004810d219a4564361856d0afa1c643d04047852e0dec105829d000a04a40cf9037054213a4a158efc806f005c013821f0aae004414e85ad006e13341f291e7229222e482a856d0aee0a5ca1581910076082c0be803302660ebc17f95550c9602c407b8e3e807700141f68052806f004405781570079009e01383f1006e001401d81ac807f021417f403b804e00ec1f88037002200f60028113071100ee1f88037000a041a01bc005001a07a2013c025002e00443d28827004e001409981a505fe0fb414e801f09be00a61958016804f0fc40c883dd0a8e009c02e8009124e0e22013c05306f61d1c1ee80050f4a0a741028011104e005c094855d01b20e2424e843312464cbc01c80ff0f1e0214781820b052d0096057815703760d8a00bc017052a004400281e9006607b200bc295002200142d387a5104e005c1f684e70266055c0ad874706f60f2417f80f1004a04a4004810d003e154401389070f5a1ea43538561264222dc30d869c804f00443d288270012043426880f1053a20e4ae18297053609140c64025852a00141e482ff0f4a0fb41bd874709ce056c3b29179068a241448382972082229c3fd88390036007c1c085511f7610c418182090e42186c16a8386803716643be80d524461e1c1d7866500fe009200bc295000a139c14a809907361ac400887a5104e0a543a3837b0f5a241c48488a7107221ecae18297002e04a4004810d003e07247dd84310e6a0bfc390861b04121e6c37183af2316087c9108089003601e200bc29500221e94413877d06f61ac43a387ad121221ec14e8017043e462c0df83af05fe01fc0858878802f0a5400887a5104e005c3b2837b0d621d1c3d689071072570c14b890520820a7401383af06b2488c21382fe804f4a840f640178d62007c1918afe802300dc372829d007604cc04c801f004e00340088017007a0564014403d800a1c8401e9067054100a604c800504ce056c00f8551001a13540998fbb11ce23bc7e987fd18da0a842a987ed0782419c09f817b00be0f7c3f290b70ca204a200bc1ed0076009c00685570656005a00ec0d101ae3f2c0ab4017802200ec0138037003e1d0c04c80050dca0a7419e862707d20b5c1e8877105f20cb485387210332097a008c03b003e026401b829d000a004446888d5106a229c00b802909ce011c19582dd0679005e00888d5114e234441a803b004e003400f80370dca0a7400e801701e244d44d5857f06ae0dd402b82dd0e6a10c414b82090c36015200bc6a711aa229c469887111a243ac00283af0b2e007c04c80af019210ac47c84050a12536c14b801700b6139a00bc00d0112235445388d1106a10c430d8047002e1cd200ec01111aa229c469887111a243ac41a800500760ebc2cb8027001a007c04c8133006e0a7492280af01921ab421588f9080a1424a6d8047052e0224257826708621cd430d8017841204d2008c03b004e003400b86a70d5a055c922803b002e1ab40ab8027013204cc00e81ed001a1b94030816527f213a42a983e50022002427e859d06c252fc3dc8a20803b001401d86e505c6005c00f8099007e013400e836e809b0f6437a403f85fe0264002804c803b0bfc01d8099000a01343738665000a00ec04c82a1075e0bfc05886a7004e0034356815707ca21f42cb8037003e1d0c2d781650aae007401f800b249e047a00ec165001a0f9409985af0dca014424d8fc90aee15fc069801d19490146006855702ca0f942d780510a7613bc2f287de80a31b943a680510656407a028d0d50f361ee484a403f8dce19943b883e50d4e0a7421190430766469c390879b0f4215ac2b6853b09361ee44dd8a910bce0aac7214017800a00ec372801705fe0b8c37981c900a2139a00bc01711ce3f4c01d8027001a02640028133053a00fc390805b04ce31b403182a101e20f949ec84cf135613a42a9809528961f043a5403f8076009c372803f00c7032400b88e521d600ec1d78099015e23e428c85970856239c4388405106a00dc00f8743053a018c023830480c700ec013800d053a0014104818701121bcc30d8134807f003404c80f1226a512c4d5837500c5005e01d8027001a00dc00f874301321b9400b803f0192)))) (q (q (ReplayFast.packedGroup 6 0x14c0b28061085d016e02d804a80ef031c035818280e70e4403081b080e304c417f406f825a0bfa036c12f05fd006e00d82fe8033006417f406b83520bfa034c0c105fd019e26b82fe80cb132c17f406381e60bfa030c0ef05fd016e07582fe80b302f417f405781720bfa02ac07305fd014e03e82fe80a3039417f402d801200b2026c009026d00ae013802a808f0024443404580122562020c00901bd00ee00484768073002c1f3403780120312019c009032900a6004895e804f002417c40218012043200ec3f107a9006e26a821e8033020410f40178786087a00ac07b043d0046041821e801b413410d400b80660264005800d015e04cc0088015035e1d3c1c783850da21b3400482df0d520f1486a9168802b002c00c800503d200440048133001a0264057800b053a0f7c16f801700360574355914d120a242446b8014803703c487f93570b0e10e41c140178016004404c800d015e03c416f800902660a7400b882721fe1af42c38382802f026414e800b001a02bc21d83df000a07a435395ad1212235c4828011002b007c07886e51fa600140f4809907be1dac0c48009124e0bb42d3813302e2098c00a86650c7a005c9fc906d0b6a0a8200bc21f08a21bba00ac099000a4a4c3cd825b00ae1c8463682a08023001404c800b053a04a42cc801702ba007c160801103d21aac89d890521464104059801505fe0f7c1e8843b031228f47cf904729f20ebc05582550cca030413a4015800a002c0068099015e005c00881e9003e04a40ae86ab2276242446b8905002a0a743c481d5075e087c15393dd0aa60f0480988ea802f003404c80af0016005c2688019863e07b200bc00d013202bc00581af033e007c094800503d21d942d386e50b320a7400b8905214641041ef843b07a206247888fdb29f2411c1438f971bc222242ee825908860eac46040178eca06bc21d9136802b3f4c0028099054204a400f8881004d003614e800508fe003417f80d7002a005c00c801d06ae006c08294c5013207a435883df0ed656b428b8905120e24241d790a32082229c43d8f11091e1a4c10f802102520f4400f81ed27c630fc1504021800a167c3d08435003e1c841508543235d006e00e83570032005c00a86e5001a0bfc06b80050036026409981e90d620f7c3b595ad0a2e24144838909075e428c7e988a710f63c442478693043e00a40108e931d320f441a6859f0f4210d42d9801f0e420a8445f87410a861d5c2c9885b09f213d42ea8145077500a64a683d11d29008600a8005003600741ab801703d2003417f809900160f7c3b58517075e035c35895ad121221ec247821f09a624148518f110d263f4c0b8829d0dfa0ef432e84d30d2600140998099035610bc2bf8c81115e0ecc15085d919a2099a00ec00d071200749c7800a803b005c002829d001a11fc08281e90d620264005801505fe035cab5857f07be10ec3b595ad0a2e241448483af21463f4c43d8f11091e1a4c10f84d3115e00a464040198b0215f43b18017002a003417f80d708fe002c14e800500320d5c00e8105013207a43588d5f0a2e0f7c4828909075e428c7e9887b1e22123c349821f09a622bc010802985420ecc6688027863e099a00ec00b2ac2006e006838880330034005956b0711005e0068389002a002ca8f8099001a0f4480e84be802b0a7423f8017002a1b7c1318f7a802f005c112800b0e9e003417f847f053a007c258821f003204140b8838f22d2204c2bd8103012e155c1e44019801a0bfc00583c9071205a45e34017801a005a008c2c12af1003600680990065003600882eb0d5a11fc14e8005003604a400483df001a1b7c0e982631f3e0c9417682f90b3e253406080d30f3632dcae080410905003623f8011053a002c01283790dba00340b8801b02521dc43a785ad00120014185801902ee075c3964019804a002c1c7817124c60014012801b0252002c18f84e70286007c2a8847f00220a741bc86dd00e20c2c00e82ed071e003400482eb249621dc7e9841719a21c841d98f070ba6006404080bd04060114309910c804b007c002802480370f7c3be801f000a0c2c00882eb0d5a11fc005829d069a2c5400d82ed003a00961908232803b05cc006401b8dbe0c9c7cf4011800a004400e81ad07be0014185800b003604a41a6838f02e20a74012823922bd0096005838f1392003200ec0110dca02ea00dc6e5000a1df40934011803a006c2c68011043e4c9c44d904b21d6129c1ed847f0d62123486388f901ba158c013814109ae009200dc005035a00140e9802905da135c01b807f025221e43b2801b11ea0abc1ef4029800a074c008821f06ba0f7a008c00b00520044094801f003a0c841ee8171000a136401b82ed0b2e002408686eb053a25b41ef843b03121dac24880d1231210ba01bc009021a11fc14e80c110f2142c03f8982805300440948009000a02640e681bb041e25fc02e4025854a0aa47b48f1d15de3bca008c00500221d94019801f2b4e2414820801b0efa009409d8029033e001411d82ed08560f443b285990efa169400f819f2b4e3784482888903120f7a019c34b001500a63b286b1000a02640dd89170632009c3d18294804b009400e4027875e0eb2012c6b10efa007c0cf85430e521d04ad38069120e1994453917128fd0076002801183d2) (q (ReplayFast.packedGroup 5 0xd41798044801f059407a80c7001e53640c1814f26ba0acc025400f82ca03d4008801526ba1e9c2178023132a013a004c021001200bc00e801b036e0f74006802f004e0014010830b000e0024005816501ea003c014909517a203e415f897b0046265409c400f803a0014010830b0016001c0e9876b0312167c01385a70002164c2728047001e007c3d3838b0a8647ac1ab81c30f52241448391091112229c30d842918e6004c23987210d8a005c015401d800a001c01081d3061600bc005801d036e0f74006876b005a011c00f87a7071647ac1ab81c30f520d24483402d83a60bac0148bd12452034407e81c3144a0ab2014c263006d00760138005000e00840e98009005e00042c984f109ca01a400e800d05020bac0c4876b1d6a0024034859f004e00ec23d849d00ca10a41bf82ac8043001c004802f0002164c27884e5000a168c04c81bb03a2017410c80270b3e01a4006815105021dac00e82eb0036422c44d888b085211ec5668058803701ac00d401d804e002403482810062019c2fd804300e200740354007801200bc005800500420bac00f8321005a02640e8805d0632009c003802900d209ec14086870bf21714161804b00de00fc035841905ea189442b923a805b007c190800b005e0004002830b07ba05941c890bf0f4e01e402682ad029e0bb4088807480430084375802c8063019c01d402f80320014017400180320014000802f869e00ba000c00500020a842aa830b001644440a9831f0252007c19083dd02ca03d40c183d100a601040f480b5033e072c01c8721006242bc9ae404182ca0e443cc90c28003001404c80010aaa06ec10e4001813206ec58b9111001a026402e859b000a06ec18c81d1001604a41a68055000200fc1f0805b00a2015c03782910502019c1cf804080b70adc001827080ab5244005806900b60154039814b215e00e416082f10d260a02039c0690b360984028827b00de118c9cc405ba0f2016c0258051004500e61a088548017002c002844b007101662fd801c8033073400c402d8f9a00b200cc01907a207247a7807d036a0f7400c82c1033e1b240394019803e00140da83dd00fa05d41e48061275a0fb4006801903d2403c48388390ff61d1c05a815b001215445e2873500f60c0c30d820905aa030c09f817b00be08d409a8296803300140da83dd00fa05d41e48061275a0fb4004830b1df242fc03990c3003e0bac15686a700b2157c00c804a80f7001439087392b9a0a8200dc01b00f501f600583a680770024034803a80e701840398391224901ee0348070801b0f7c03d8099001901ee0dd83de80f30594039405380aa) (ReplayFast.packedGroup 3 0x7440dd8099000a003c0e7800b2376019c166806f00da129c034803f0066000a008c1d103760264002800f039e004401e400380063e5a008c02f000e04a404c80010b260014845889d113e4104433801129e601a4025806f00be00fc032829718f20b32008c7670019003e21f8167004a001c094802f0002002c002800982ca06c400683570722074c62f801e800f00040058019000a001c01081d300120bb4007819107ba003400893ad006a070c80789051fa60bec3908044802300840c883dd001e001400482ed0002002c07e806102220ab2007c021004a00bc00280210012001c185800b00320594007806100ee))) (q (ReplayFast.packedGroup 2 0x226c44e90eb1fa641044b78a328013000c0008007025200bc005800503a206dc1ee80fd001a0f4415687670956007c3948c3f11fa23ec43588a72106089a001c001000e04a4017800b000a000c00480250007001400381290002164c04c81bb002208643b2800305d6422c44e8fd32082304c00f4003805e) (q (ReplayFast.packedGroup 1 0x229ca53839a8007000c0038129005e00141ee80d903a201ac024801a8007007c00580030012018c03080d1000e04a40008593000a0c841ee82cd264e) (ReplayFast.packedGroup 0 0xe04a4000801f0e5200bc1908003013200347ed88fb063e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35662 : (runProg 6 (evenMask 217) (s35662,get4 s35662 0) p35662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z924 90),Z4564,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1859,(R Z5293 u112 112),Z1859,Z1859⟩,⟨(R u49 Z2578 49),(R Z6797 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,Z3708,Z180,Z180⟩,⟨Z1114,Z4768,Z1114,Z1114⟩,⟨Z1999,(R Z5501 u112 112),Z1999,Z1999⟩,⟨Z2764,(R Z7073 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z348,Z3880,Z348,Z348⟩,⟨(R Z1382 u28 28),(R Z4947 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2204,(R (R Z5746 u93 93) u112 112),Z2204,Z2204⟩,⟨Z2874,(R Z7521 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u92 Z611 92),(R Z4233 u112 112),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1604,Z5029,Z1604,Z1604⟩,⟨(R u109 Z2327 109),(R Z5864 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),(R Z7700 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4588,Z979,Z979⟩,⟨Z1886,Z5353,Z1886,Z1886⟩,⟨Z2639,(R (R Z6855 u64 64) u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,(R Z4821 u112 112),Z1160,Z1160⟩,⟨Z2051,(R Z5554 u112 112),Z2051,Z2051⟩,⟨Z2784,(R Z7206 u94 94),Z2784,Z2784⟩⟩,⟨⟨Z383,(R Z4029 u112 112),Z383,Z383⟩,⟨(R u92 Z1444 92),Z4964,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2227 107),Z5767,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R (R Z7574 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z724,(R Z4295 u112 112),Z724,Z724⟩,⟨(R u16 Z1628 16),(R Z5047 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6198 u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3209 u94 94),(R (R Z7796 u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R Z4676 u112 112),Z1018,Z1018⟩,⟨Z1944,(R Z5392 u112 112),Z1944,Z1944⟩,⟨(R Z2678 u124 124),Z6951,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨Z1189,(R Z4873 u124 124),Z1189,Z1189⟩,⟨Z2067,Z5668,Z2067,Z2067⟩,⟨Z2818,Z7405,Z2818,Z2818⟩⟩,⟨⟨(R u14 Z466 14),(R Z4077 u93 93),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1490,Z4996,Z1490,Z1490⟩,⟨(R u43 Z2244 43),(R Z5783 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7652 u24 24) u88 88) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z784 16),Z4384,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1768,Z5207,Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩⟩,⟨⟨⟨Z158,Z3641,Z158,Z158⟩,⟨Z1071,Z4734,Z1071,Z1071⟩,⟨Z1980,(R Z5463 u93 93),Z1980,Z1980⟩,⟨(R u113 Z2726 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z325,Z3848,Z325,Z325⟩,⟨(R u90 Z1290 90),Z4930,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2100 u112 112),(R Z5711 u93 93),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2838,(R Z7457 u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u43 Z532 43),(R Z4104 u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1577,Z5012,Z1577,Z1577⟩,⟨(R u45 Z2307 45),(R Z5823 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7669 u24 24) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4514 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),(R Z5267 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z4570 u112 112),Z936,Z936⟩,⟨Z1867,(R Z5305 u112 112),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R (R Z6820 u24 24) u88 88) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z186,Z3718,Z186,Z186⟩,⟨Z1127,(R Z4779 u112 112),Z1127,Z1127⟩,⟨Z2017,(R Z5527 u112 112),Z2017,Z2017⟩,⟨Z2771,(R (R (R Z7109 u24 24) u88 88) u94 94),Z2771,Z2771⟩⟩,⟨⟨Z352,Z3884,Z352,Z352⟩,⟨(R u92 Z1387 92),Z4951,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2212 43),Z5755,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,(R Z7534 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4240,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1608,(R Z5033 u124 124),Z1608,Z1608⟩,⟨(R u45 Z2331 45),(R Z5868 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3184 u64 64),(R Z7773 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R Z4604 u112 112),Z985,Z985⟩,⟨Z1890,(R (R Z5368 u93 93) u112 112),Z1890,Z1890⟩,⟨Z2647,(R (R Z6889 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1165,(R (R Z4854 u93 93) u112 112),Z1165,Z1165⟩,⟨Z2055,(R Z5577 u112 112),Z2055,Z2055⟩,⟨Z2795,(R (R Z7233 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R Z401 u80 80),Z4036,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z4969,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u107 Z2232 107),(R Z5771 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R Z7597 u94 94),Z2958,Z2958⟩⟩,⟨⟨Z767,Z4314,Z767,Z767⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5051 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6356 u24 24) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7826 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z4694 u112 112),Z1025,Z1025⟩,⟨Z1956,(R (R Z5409 u112 112) u124 124),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z6962 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3821,Z296,Z296⟩,⟨Z1194,(R Z4894 u112 112),Z1194,Z1194⟩,⟨Z2078,(R Z5675 u112 112),Z2078,Z2078⟩,⟨Z2822,Z7419,Z2822,Z2822⟩⟩,⟨⟨(R u90 Z488 90),Z4082,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u14 Z1527 14),Z5000,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u43 Z2248 43),Z5789,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7656 u24 24) u88 88) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4404 u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1772,(R Z5224 u93 93),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3262⟩⟩,⟨⟨⟨Z162,Z3656,Z162,Z162⟩,⟨Z1091,Z4739,Z1091,Z1091⟩,⟨Z1985,Z5467,Z1985,Z1985⟩,⟨Z2742,(R Z7004 u94 94),Z2742,Z2742⟩⟩,⟨⟨Z331,Z3860,Z331,Z331⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z4934 u124 124),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5715 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2843,Z7493,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R Z4112 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1581,(R Z5016 u112 112),Z1581,Z1581⟩,⟨(R u109 Z2313 109),(R Z5831 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3119 45),(R (R Z7675 u24 24) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4533 u93 93) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),Z5271,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6628 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z953,Z4576,Z953,Z953⟩,⟨Z1876,Z5317,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z190,Z3735,Z190,Z190⟩,⟨(R (R Z1142 u88 88) u94 94),Z4785,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2022,(R Z5541 u93 93),Z2022,Z2022⟩,⟨Z2775,(R Z7137 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z358 16),Z3976,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1394 92),Z4956,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2217 43),Z5759,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2891 u88 88),(R Z7545 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u109 Z659 109),Z4248,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1618,Z5038,Z1618,Z1618⟩,⟨(R u45 Z2335 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7779 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z4626,Z992,Z992⟩,⟨Z1913,Z5376,Z1913,Z1913⟩,⟨Z2661,(R Z6916 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u14 Z262 14),Z3774,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1169 u24 24),Z4861,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2059,(R Z5653 u93 93),Z2059,Z2059⟩,⟨Z2807,(R Z7260 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4058,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1467,Z4975,Z1467,Z1467⟩,⟨(R u107 Z2236 107),Z5775,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2979 90),(R Z7602 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4350 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5055 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),Z6420,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3238,Z7844,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1035 92),(R Z4704 u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1966,(R Z5420 u93 93),Z1966,Z1966⟩,⟨Z2705,(R (R (R Z6973 u24 24) u88 88) u94 94),Z2705,Z2705⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R Z1198 u88 88),Z4921,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2085,(R Z5698 u112 112),Z2085,Z2085⟩,⟨Z2830,(R (R Z7427 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,⟨(R u14 Z1535 14),(R Z5004 u93 93),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u43 Z2252 43),Z5798,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3045 107),(R (R Z7660 u24 24) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4474,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1779,(R Z5247 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3299⟩⟩,⟨⟨⟨Z167,Z3672,Z167,Z167⟩,⟨Z1100,Z4743,Z1100,Z1100⟩,⟨Z1989,Z5471,Z1989,Z1989⟩,⟨Z2750,Z7012,Z2750,Z2750⟩⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4938,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨Z2155,(R Z5721 u93 93),Z2155,Z2155⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7504 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4200,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1585,Z5020,Z1585,Z1585⟩,⟨(R u109 Z2317 109),(R Z5845 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),(R (R Z7680 u24 24) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4544 u93 93) u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1837,Z5275,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6722 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z4580 u124 124),Z960,Z960⟩,⟨Z1882,Z5333,Z1882,Z1882⟩,⟨Z2626,(R Z6850 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),Z4803,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2047,(R Z5546 u112 112),Z2047,Z2047⟩,⟨Z2780,Z7167,Z2780,Z2780⟩⟩,⟨⟨Z366,Z4009,Z366,Z366⟩,⟨Z1412,Z4960,Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z5763 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4280,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1622 u93 93),Z5043,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6124 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3205,(R Z7788 u94 94),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z4640 u124 124),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u109 Z1930 109),Z5380,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z6938,Z2670,Z2670⟩⟩,⟨⟨Z277,Z3803,Z277,Z277⟩,⟨Z1185,(R Z4865 u124 124),Z1185,Z1185⟩,⟨Z2063,Z5663,Z2063,Z2063⟩,⟨Z2813,Z7278,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z437 65),Z4066,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1484,(R Z4991 u93 93),Z1484,Z1484⟩,⟨(R u107 Z2240 107),(R Z5779 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2991 90),Z7618,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4364,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1749,Z5199,Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R (R (R Z6458 u24 24) u88 88) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1056,Z4716,Z1056,Z1056⟩,⟨Z1970,(R Z5449 u112 112),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z316,Z3830,Z316,Z316⟩,⟨Z1267,(R Z4926 u93 93),Z1267,Z1267⟩,⟨Z2094,Z5707,Z2094,Z2094⟩,⟨Z2834,(R (R Z7431 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,⟨Z1573,(R Z5008 u93 93),Z1573,Z1573⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5810 u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7664 u24 24) u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4492,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1784,Z5257,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z6569 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨Z175,Z3683,Z175,Z175⟩,⟨Z1104,Z4747,Z1104,Z1104⟩,⟨Z1993,(R Z5489 u112 112),Z1993,Z1993⟩,⟨Z2758,(R Z7026 u64 64),Z2758,Z2758⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1360,Z4943,Z1360,Z1360⟩,⟨Z2178,(R (R Z5738 u93 93) u112 112),Z2178,Z2178⟩,⟨Z2868,(R (R Z7509 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z576 16),Z4215,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1589,(R Z5024 u112 112),Z1589,Z1589⟩,⟨(R u109 Z2323 109),(R Z5855 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u90 Z920 90),Z4556,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1852,(R Z5282 u124 124),Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z6755 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z926 90),Z4566,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1862,(R Z5298 u112 112),Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z3710,Z182,Z182⟩,⟨Z1115,Z4772,Z1115,Z1115⟩,⟨Z2000,(R Z5502 u112 112),Z2000,Z2000⟩,⟨Z2768,(R Z7086 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z349,Z3881,Z349,Z349⟩,⟨(R Z1383 u28 28),Z4948,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2205,(R Z5752 u93 93),Z2205,Z2205⟩,⟨Z2877,(R Z7531 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R Z613 u80 80),(R Z4234 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1605,Z5030,Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R Z5865 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3180 u64 64),(R Z7769 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z981,Z4592,Z981,Z981⟩,⟨Z1887,(R Z5358 u112 112),Z1887,Z1887⟩,⟨Z2643,Z6865,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z4839,Z1161,Z1161⟩,⟨Z2052,(R Z5561 u112 112),Z2052,Z2052⟩,⟨Z2785,(R (R Z7215 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z386,(R Z4030 u112 112),Z386,Z386⟩,⟨(R u92 Z1445 92),Z4965,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2228 107),Z5768,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2947,(R (R Z7575 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨(R u16 Z732 16),(R Z4296 u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R Z5048 u112 112) u124 124),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6302 u24 24) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u94 94),Z7803,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z4680,Z1019,Z1019⟩,⟨Z1946,(R Z5398 u112 112),Z1946,Z1946⟩,⟨(R Z2679 u124 124),Z6954,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z292,Z3817,Z292,Z292⟩,⟨Z1190,Z4875,Z1190,Z1190⟩,⟨Z2068,(R Z5669 u124 124),Z2068,Z2068⟩,⟨Z2819,(R (R Z7411 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u14 Z472 14),(R Z4079 u93 93),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1521,(R Z4997 u112 112),Z1521,Z1521⟩,⟨(R u43 Z2245 43),Z5784,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7653 u24 24) u88 88) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z785 16),Z4392,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1769,Z5212,Z1769,Z1769⟩,⟨(R u113 Z2512 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3258⟩⟩,⟨⟨⟨Z159,Z3652,Z159,Z159⟩,⟨Z1072,Z4735,Z1072,Z1072⟩,⟨Z1981,Z5464,Z1981,Z1981⟩,⟨Z2731,(R Z7001 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,⟨(R Z1306 u93 93),Z4931,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2101 u112 112),(R (R Z5712 u93 93) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2839,Z7474,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z542 107),Z4106,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1578,Z5013,Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z5828 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4516 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1802 43),Z5268,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z4571 u112 112),Z941,Z941⟩,⟨Z1869,(R Z5306 u112 112),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,Z3719,Z187,Z187⟩,⟨Z1128,Z4780,Z1128,Z1128⟩,⟨Z2018,Z5531,Z2018,Z2018⟩,⟨Z2772,(R (R Z7110 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R u92 Z1388 92),Z4952,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2213 43),(R Z5756 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2888 u88 88),(R (R Z7538 u64 64) u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4242 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1615,Z5035,Z1615,Z1615⟩,⟨(R u45 Z2332 45),(R Z5872 u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3185,(R (R Z7775 u64 64) u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z4608,Z986,Z986⟩,⟨(R u45 Z1892 45),(R Z5372 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2648,(R Z6892 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨Z1166,(R Z4858 u93 93),Z1166,Z1166⟩,⟨Z2056,(R (R Z5578 u112 112) u124 124),Z2056,Z2056⟩,⟨Z2796,(R (R Z7234 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z402 u88 88),(R Z4040 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z4971,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u107 Z2233 107),Z5772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R Z7599 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R Z772 u80 80),(R Z4326 u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5052,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6402 u24 24) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3235 u64 64),Z7834,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1029 92),(R Z4696 u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1959,(R Z5410 u112 112),Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z6963,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3823,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),(R (R Z4895 u112 112) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2079,(R Z5682 u112 112),Z2079,Z2079⟩,⟨Z2823,(R (R Z7423 u24 24) u88 88),Z2823,Z2823⟩⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,⟨Z1528,Z5001,Z1528,Z1528⟩,⟨(R u43 Z2249 43),(R Z5791 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7657 u24 24) u88 88) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4408,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1774,Z5225,Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩⟩,⟨⟨⟨Z164,Z3658,Z164,Z164⟩,⟨(R Z1093 u93 93),(R Z4740 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1986,(R Z5468 u112 112),Z1986,Z1986⟩,⟨Z2746,(R Z7005 u94 94),Z2746,Z2746⟩⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,⟨(R u90 Z1341 90),Z4935,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5716 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R Z7500 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z551 107),Z4114,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1582,Z5017,Z1582,Z1582⟩,⟨(R u109 Z2314 109),(R Z5838 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3121 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4534 u93 93) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5272 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6700 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z4577 u124 124),Z954,Z954⟩,⟨Z1877,(R Z5322 u112 112),Z1877,Z1877⟩,⟨(R u113 Z2614 113),(R Z6830 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z191,Z3737,Z191,Z191⟩,⟨(R (R Z1143 u88 88) u94 94),Z4789,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2043,Z5543,Z2043,Z2043⟩,⟨Z2776,(R Z7142 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z360,Z3984,Z360,Z360⟩,⟨(R u92 Z1395 92),Z4957,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2218 43),Z5760,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2892 u88 88),Z7547,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4252,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1619 u93 93),Z5040,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6056 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3196,(R (R Z7781 u64 64) u94 94),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z4628,Z993,Z993⟩,⟨(R u109 Z1918 109),(R Z5377 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,Z6933,Z2664,Z2664⟩⟩,⟨⟨(R u14 Z264 14),Z3794,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1170 u24 24),Z4862,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2060,(R (R Z5658 u93 93) u112 112),Z2060,Z2060⟩,⟨Z2808,(R Z7261 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,(R Z4976 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2237 107),(R Z5776 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2982 90),(R (R Z7604 u64 64) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z776,(R Z4352 u112 112),Z776,Z776⟩,⟨Z1731,Z5056,Z1731,Z1731⟩,⟨(R u49 Z2491 49),(R (R Z6450 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3239,(R Z7845 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),(R Z4706 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,Z5421,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z308,Z3827,Z308,Z308⟩,⟨(R Z1199 u88 88),Z4922,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2087,(R (R Z5699 u112 112) u124 124),Z2087,Z2087⟩,⟨Z2831,(R (R Z7428 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u90 Z501 90),Z4094,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u14 Z1539 14),(R Z5005 u93 93),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u107 Z2270 107),(R Z5802 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3047 u124 124),(R (R Z7661 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4476,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1780,Z5248,Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3305⟩⟩,⟨⟨⟨Z172,Z3677,Z172,Z172⟩,⟨Z1101,Z4744,Z1101,Z1101⟩,⟨Z1990,Z5472,Z1990,Z1990⟩,⟨Z2754,Z7013,Z2754,Z2754⟩⟩,⟨⟨Z336,Z3868,Z336,Z336⟩,⟨(R u92 (R u90 Z1349 90) 92),Z4940,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨Z2175,(R (R Z5727 u93 93) u112 112),Z2175,Z2175⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7506 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4212 u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1586,Z5021,Z1586,Z1586⟩,⟨(R u109 Z2320 109),(R Z5846 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z906,(R Z4548 u93 93),Z906,Z906⟩,⟨Z1841,Z5276,Z1841,Z1841⟩,⟨(R u113 Z2554 113),(R Z6730 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,Z4582,Z968,Z968⟩,⟨Z1883,(R Z5335 u112 112),Z1883,Z1883⟩,⟨Z2628,(R Z6851 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4808 u112 112),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2048,Z5547,Z2048,Z2048⟩,⟨Z2781,(R (R Z7190 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u16 Z368 16),Z4010,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z4961 u112 112),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u43 Z2224 43),Z5764,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4284,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1623,(R Z5044 u124 124),Z1623,Z1623⟩,⟨(R u109 Z2360 109),(R Z6133 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3206 u94 94),(R (R Z7790 u64 64) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4648,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u109 Z1931 109),Z5381,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,Z6942,Z2673,Z2673⟩⟩,⟨⟨Z283,Z3810,Z283,Z283⟩,⟨Z1186,Z4866,Z1186,Z1186⟩,⟨Z2064,Z5664,Z2064,Z2064⟩,⟨Z2815,(R Z7286 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1487,Z4992,Z1487,Z1487⟩,⟨(R u107 Z2241 107),(R (R Z5780 u112 112) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R Z7626 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4366,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1754,(R Z5203 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R (R Z6459 u24 24) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,Z4720,Z1057,Z1057⟩,⟨Z1975,(R Z5454 u93 93),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z319,Z3831,Z319,Z319⟩,⟨(R Z1279 u26 26),Z4927,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2096 u112 112),(R Z5708 u93 93),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2835,(R (R Z7432 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u43 Z522 43),(R Z4101 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1574,(R (R Z5009 u93 93) u124 124),Z1574,Z1574⟩,⟨(R u45 Z2299 45),Z5816,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7665 u24 24) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4494 u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u43 Z1789 43),(R Z5258 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z6571 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨Z176,Z3684,Z176,Z176⟩,⟨Z1105,(R Z4748 u124 124),Z1105,Z1105⟩,⟨Z1994,(R Z5494 u112 112),Z1994,Z1994⟩,⟨Z2760,(R Z7030 u64 64),Z2760,Z2760⟩⟩,⟨⟨Z344,Z3876,Z344,Z344⟩,⟨Z1371,Z4944,Z1371,Z1371⟩,⟨Z2201,(R (R Z5743 u93 93) u112 112),Z2201,Z2201⟩,⟨Z2869,(R (R Z7510 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z589 u28 28),Z4216,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1590,Z5025,Z1590,Z1590⟩,⟨(R u109 Z2324 109),(R Z5856 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3153 u93 93),(R (R (R Z7686 u24 24) u64 64) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z921,Z4558,Z921,Z921⟩,⟨Z1853,(R Z5287 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z6781 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z927 90),Z4568,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1863,(R Z5303 u112 112),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R Z6809 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z184,Z3713,Z184,Z184⟩,⟨(R Z1116 u24 24),(R Z4773 u93 93),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2006,(R Z5521 u93 93),Z2006,Z2006⟩,⟨Z2769,(R Z7094 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z350,Z3882,Z350,Z350⟩,⟨(R Z1385 u28 28),(R Z4949 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2206,Z5753,Z2206,Z2206⟩,⟨Z2878,(R Z7532 u94 94),Z2878,Z2878⟩⟩,⟨⟨Z618,(R Z4235 u112 112),Z618,Z618⟩,⟨Z1606,(R Z5031 u112 112),Z1606,Z1606⟩,⟨Z2329,(R (R Z5866 u112 112) u124 124),Z2329,Z2329⟩,⟨(R Z3181 u64 64),(R Z7770 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z35,Z35⟩,⟨Z983,Z4600,Z983,Z983⟩,⟨Z1888,Z5362,Z1888,Z1888⟩,⟨Z2645,Z6869,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1162,(R Z4844 u112 112),Z1162,Z1162⟩,⟨Z2053,(R Z5567 u112 112),Z2053,Z2053⟩,⟨Z2786,(R (R (R Z7229 u24 24) u88 88) u94 94),Z2786,Z2786⟩⟩,⟨⟨Z392,(R Z4031 u112 112),Z392,Z392⟩,⟨(R u92 Z1447 92),Z4967,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2229 107),(R Z5769 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,(R (R Z7576 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z750,Z4300,Z750,Z750⟩,⟨(R u92 Z1658 92),(R Z5049 u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6304 u24 24) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7818,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z87,Z87⟩,⟨(R u92 Z1023 92),(R Z4684 u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1953,(R Z5403 u112 112),Z1953,Z1953⟩,⟨(R Z2680 u124 124),(R Z6958 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3818,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1191,(R Z4878 u112 112),Z1191,Z1191⟩,⟨Z2069,Z5670,Z2069,Z2069⟩,⟨Z2820,(R Z7414 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z477 14),(R Z4080 u93 93),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u14 Z1522 14),Z4998,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u43 Z2246 43),(R Z5786 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3015 43),(R (R (R Z7654 u24 24) u88 88) u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u16 Z786 16),Z4400,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1770,(R Z5217 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3260⟩⟩,⟨⟨⟨Z160,Z3653,Z160,Z160⟩,⟨(R Z1089 u93 93),Z4736,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1982,Z5465,Z1982,Z1982⟩,⟨Z2734,(R Z7002 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z329,Z3858,Z329,Z329⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z4932 u112 112),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5713 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R (R Z7489 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z545 107),Z4108,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1579,Z5014,Z1579,Z1579⟩,⟨(R u45 Z2311 45),(R (R Z5829 u112 112) u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3108 45),(R (R Z7673 u24 24) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4520 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),Z5269,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6616,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R Z4572 u112 112),Z944,Z944⟩,⟨Z1873,(R Z5307 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,⟨Z1131,(R Z4781 u124 124),Z1131,Z1131⟩,⟨Z2020,(R Z5532 u93 93),Z2020,Z2020⟩,⟨Z2773,(R (R Z7114 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z355 16),Z3886,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1391 92),Z4954,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2214 43),Z5757,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2889 u88 88),Z7541,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4244 u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1616,Z5036,Z1616,Z1616⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5982 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3186,(R Z7776 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z4612 u124 124),Z988,Z988⟩,⟨(R u45 Z1898 45),Z5373,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2651,(R (R Z6905 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3771,Z247,Z247⟩,⟨Z1167,Z4859,Z1167,Z1167⟩,⟨Z2057,(R Z5579 u112 112),Z2057,Z2057⟩,⟨Z2797,(R (R Z7236 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4054,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1456 92),Z4973,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2234 107),Z5773,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2971 u26 26),(R Z7600 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z773 u80 80),Z4330,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5053,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6404 u24 24) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3236 u64 64),Z7835,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1030 92),(R (R Z4698 u112 112) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1962,(R Z5411 u112 112),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6967,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3824,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1196 u88 88),(R Z4896 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2081,(R Z5688 u112 112),Z2081,Z2081⟩,⟨Z2827,(R (R (R Z7425 u24 24) u88 88) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u90 Z495 90),Z4084,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u14 Z1529 14),(R Z5002 u93 93),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u43 Z2250 43),Z5792,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7658 u24 24) u88 88) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4412 u124 124),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1775,(R Z5230 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R (R Z6481 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3292⟩⟩,⟨⟨⟨Z165,Z3668,Z165,Z165⟩,⟨(R Z1094 u93 93),Z4741,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1987,Z5469,Z1987,Z1987⟩,⟨Z2748,(R (R Z7008 u64 64) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z333,Z3862,Z333,Z333⟩,⟨(R u90 Z1342 90),Z4936,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5718 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R (R Z7501 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z554 107),Z4116,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1583,(R Z5018 u124 124),Z1583,Z1583⟩,⟨(R u109 Z2315 109),(R Z5843 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3124 45),(R (R Z7678 u24 24) u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z883,(R (R Z4536 u93 93) u112 112),Z883,Z883⟩,⟨(R u107 Z1828 107),Z5273,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,(R Z4578 u124 124),Z957,Z957⟩,⟨Z1879,Z5328,Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z6848 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z192,Z3739,Z192,Z192⟩,⟨(R Z1144 u88 88),(R Z4794 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2044,Z5544,Z2044,Z2044⟩,⟨Z2777,(R (R Z7144 u64 64) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z362 16),Z3996,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1399,Z4958,Z1399,Z1399⟩,⟨(R u43 Z2221 43),Z5761,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,Z7552,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4274,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R Z1620 u93 93),Z5041,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 Z2337 45),(R Z6098 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,(R Z7782 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z4632 u112 112),Z999,Z999⟩,⟨(R u109 Z1924 109),Z5378,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,(R (R Z6934 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z267 14),Z3799,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1172 u24 24),(R Z4863 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2061,(R Z5661 u93 93),Z2061,Z2061⟩,⟨Z2809,(R Z7262 u94 94),Z2809,Z2809⟩⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1471,Z4977,Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z5777,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,Z7607,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4358 u124 124),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1742,(R Z5197 u93 93),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3241,(R Z7847 u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z4708 u112 112),Z1042,Z1042⟩,⟨Z1968,(R Z5426 u112 112),Z1968,Z1968⟩,⟨(R u113 Z2712 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z309,Z3828,Z309,Z309⟩,⟨Z1254,Z4923,Z1254,Z1254⟩,⟨Z2088,(R Z5700 u112 112),Z2088,Z2088⟩,⟨Z2832,(R (R Z7429 u24 24) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R u90 Z505 90),Z4096,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1541 u26 26),(R Z5006 u93 93),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2272 107),(R Z5807 u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3054,(R (R Z7662 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u16 Z794 16),Z4480,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1781,(R Z5253 u112 112),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨Z173,Z3680,Z173,Z173⟩,⟨Z1102,Z4745,Z1102,Z1102⟩,⟨Z1991,(R Z5476 u112 112),Z1991,Z1991⟩,⟨Z2756,(R Z7021 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨(R u90 Z1353 90),(R Z4941 u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2176,(R (R Z5733 u93 93) u112 112),Z2176,Z2176⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z565,Z4213,Z565,Z565⟩,⟨Z1587,Z5022,Z1587,Z1587⟩,⟨(R u109 Z2321 109),(R Z5853 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3139 109),(R (R Z7682 u24 24) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4552 u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1849,(R Z5280 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z4584,Z969,Z969⟩,⟨Z1884,Z5339,Z1884,Z1884⟩,⟨Z2633,(R Z6852 u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,(R Z4815 u93 93),Z1148,Z1148⟩,⟨Z2049,(R Z5548 u124 124),Z2049,Z2049⟩,⟨Z2782,(R Z7193 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z371 16),Z4011,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z4962,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u43 Z2225 43),(R Z5765 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4293 u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1624 u93 93),Z5045,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 Z2361 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u94 94),(R Z7792 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z4656 u112 112),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1939,(R Z5385 u112 112),Z1939,Z1939⟩,⟨(R Z2675 u124 124),(R (R Z6947 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z1187,Z4867,Z1187,Z1187⟩,⟨Z2065,Z5666,Z2065,Z2065⟩,⟨Z2816,(R Z7291 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,⟨Z1488,Z4994,Z1488,Z1488⟩,⟨Z2242,(R Z5781 u112 112),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R (R (R Z7634 u24 24) u88 88) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4380 u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1755,Z5204,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R (R (R Z6460 u24 24) u88 88) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3250⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,⟨Z1064,(R Z4724 u124 124),Z1064,Z1064⟩,⟨Z1976,(R (R Z5459 u93 93) u112 112),Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z3842,Z320,Z320⟩,⟨(R u90 Z1283 90),Z4928,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2097 u112 112),(R Z5709 u93 93),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2836,(R (R (R Z7433 u24 24) u64 64) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u43 Z528 43),(R Z4102 u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1575,(R Z5010 u93 93),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z5818 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3076 u28 28),(R (R (R Z7666 u24 24) u64 64) u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4496 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),(R (R Z5263 u93 93) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2527 49),(R Z6572 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨Z178,Z3686,Z178,Z178⟩,⟨Z1112,Z4749,Z1112,Z1112⟩,⟨Z1995,(R Z5499 u112 112),Z1995,Z1995⟩,⟨Z2762,(R Z7033 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z346,Z3878,Z346,Z346⟩,⟨Z1374,Z4945,Z1374,Z1374⟩,⟨Z2202,(R (R (R Z5744 u93 93) u112 112) u124 124),Z2202,Z2202⟩,⟨Z2871,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u92 Z599 92),Z4220,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1591,(R Z5026 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z5862,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z922,Z4560,Z922,Z922⟩,⟨Z1856,(R Z5289 u124 124),Z1856,Z1856⟩,⟨Z2574,(R Z6784 u94 94),Z2574,Z2574⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z4569 u112 112),Z932,Z932⟩,⟨Z1866,(R (R Z5304 u112 112) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6811,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R Z1119 u24 24),Z4774,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2012,Z5522,Z2012,Z2012⟩,⟨Z2770,(R Z7098 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z351,Z3883,Z351,Z351⟩,⟨Z1386,Z4950,Z1386,Z1386⟩,⟨(R u43 Z2210 43),Z5754,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2880,(R Z7533 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4236 u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1607,Z5032,Z1607,Z1607⟩,⟨(R u45 Z2330 45),(R (R Z5867 u112 112) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u64 64),(R Z7771 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R Z4602 u112 112),Z984,Z984⟩,⟨Z1889,(R Z5363 u93 93),Z1889,Z1889⟩,⟨Z2646,Z6874,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1164,(R Z4849 u93 93),Z1164,Z1164⟩,⟨Z2054,(R Z5572 u112 112),Z2054,Z2054⟩,⟨Z2787,(R (R Z7230 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4032 u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z4968 u93 93),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u107 Z2230 107),Z5770,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2957,Z2957⟩⟩,⟨⟨Z764,(R Z4304 u124 124),Z764,Z764⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5050 u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6320,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7822 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1024 92),Z4692,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1955,(R Z5408 u112 112),Z1955,Z1955⟩,⟨Z2681,(R (R Z6959 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u78 78),Z3820,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,(R Z4889 u112 112),Z1193,Z1193⟩,⟨Z2076,Z5671,Z2076,Z2076⟩,⟨Z2821,Z7415,Z2821,Z2821⟩⟩,⟨⟨(R Z483 u26 26),Z4081,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1523,(R Z4999 u124 124),Z1523,Z1523⟩,⟨(R u43 Z2247 43),(R Z5787 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z7655 u24 24) u88 88) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4402 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1771,Z5223,Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3261⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨(R Z1090 u93 93),Z4737,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1984,Z5466,Z1984,Z1984⟩,⟨Z2737,(R Z7003 u94 94),Z2737,Z2737⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4933,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5714 u93 93) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,(R Z7492 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R Z4110 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1580,Z5015,Z1580,Z1580⟩,⟨(R u45 Z2312 45),(R Z5830 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3115 45),(R (R Z7674 u24 24) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4532 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z5270,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z6626 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z4574,Z945,Z945⟩,⟨Z1875,Z5312,Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z189,Z3733,Z189,Z189⟩,⟨Z1140,Z4782,Z1140,Z1140⟩,⟨Z2021,(R (R Z5537 u93 93) u112 112),Z2021,Z2021⟩,⟨Z2774,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z357,Z3974,Z357,Z357⟩,⟨(R u92 Z1393 92),(R Z4955 u93 93),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2216 43),(R Z5758 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2890 u88 88),Z7543,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u109 Z657 109),Z4246,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1617,(R Z5037 u112 112),Z1617,Z1617⟩,⟨(R u45 Z2334 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3189,(R Z7777 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z4620,Z989,Z989⟩,⟨(R u45 Z1899 45),Z5374,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,Z6912,Z2660,Z2660⟩⟩,⟨⟨(R u14 Z261 14),Z3773,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1168,Z4860,Z1168,Z1168⟩,⟨Z2058,(R Z5580 u112 112),Z2058,Z2058⟩,⟨Z2803,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2803,Z2803⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4056,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R u92 Z1464 92) u124 124),(R Z4974 u112 112),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2235 107),(R Z5774 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,(R Z7601 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z774 u80 80),Z4332,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5054 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6413 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3237,(R Z7841 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z4700 u112 112) u124 124),Z1031,Z1031⟩,⟨Z1965,Z5417,Z1965,Z1965⟩,⟨(R u49 Z2700 49),(R (R Z6971 u24 24) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3825,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1197 u88 88),(R Z4897 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2082,(R Z5693 u112 112),Z2082,Z2082⟩,⟨Z2828,(R (R Z7426 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u90 Z499 90),Z4088,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u14 Z1533 14),(R Z5003 u93 93),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u43 Z2251 43),(R Z5797 u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3044 107),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4472 u93 93),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1778,Z5234,Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3294⟩⟩,⟨⟨⟨Z166,Z3671,Z166,Z166⟩,⟨Z1095,Z4742,Z1095,Z1095⟩,⟨Z1988,(R Z5470 u124 124),Z1988,Z1988⟩,⟨Z2749,Z7011,Z2749,Z2749⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨(R u92 (R u90 Z1347 90) 92),Z4937,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5720 u93 93) u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),(R (R (R Z7503 u24 24) u88 88) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4120,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,Z5019,Z1584,Z1584⟩,⟨(R u109 Z2316 109),(R (R Z5844 u112 112) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3125 45),(R (R Z7679 u24 24) u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4540 u93 93),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1833,(R Z5274 u124 124),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,(R Z4579 u124 124),Z959,Z959⟩,⟨Z1880,(R Z5329 u93 93),Z1880,Z1880⟩,⟨(R u113 Z2617 113),(R Z6849 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z193,Z3741,Z193,Z193⟩,⟨(R (R Z1145 u88 88) u94 94),Z4798,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2046,Z5545,Z2046,Z2046⟩,⟨Z2778,Z7158,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z364 16),(R Z4008 u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1404,Z4959,Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z5762,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4276,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1621 u93 93),(R Z5042 u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6122 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3201,(R (R Z7786 u64 64) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z4636,Z1005,Z1005⟩,⟨(R u109 Z1925 109),(R Z5379 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2667,(R Z6937 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z276,Z3800,Z276,Z276⟩,⟨(R Z1173 u24 24),Z4864,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2062,(R Z5662 u93 93),Z2062,Z2062⟩,⟨Z2810,(R (R Z7264 u64 64) u94 94),Z2810,Z2810⟩⟩,⟨⟨Z429,Z4064,Z429,Z429⟩,⟨Z1477,Z4978,Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z5778,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2990 90),(R Z7611 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4360 u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1748,Z5198,Z1748,Z1748⟩,⟨(R u113 Z2506 113),(R (R (R Z6457 u24 24) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1044,(R Z4712 u124 124),Z1044,Z1044⟩,⟨Z1969,Z5444,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z310,Z3829,Z310,Z310⟩,⟨Z1266,Z4925,Z1266,Z1266⟩,⟨Z2091,(R Z5701 u112 112),Z2091,Z2091⟩,⟨Z2833,(R (R Z7430 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R Z507 u78 78),Z4098,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R (R Z5007 u93 93) u112 112),Z1572,Z1572⟩,⟨(R u107 Z2277 107),(R Z5809 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3073 u64 64),(R (R Z7663 u24 24) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 Z795 16),Z4484,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1782,Z5256,Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨Z174,Z3682,Z174,Z174⟩,⟨Z1103,(R Z4746 u112 112),Z1103,Z1103⟩,⟨Z1992,(R Z5483 u112 112),Z1992,Z1992⟩,⟨Z2757,Z7022,Z2757,Z2757⟩⟩,⟨⟨Z341,Z3874,Z341,Z341⟩,⟨(R (R u90 Z1358 90) u94 94),Z4942,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2177,(R Z5734 u93 93),Z2177,Z2177⟩,⟨Z2867,(R (R Z7508 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z567,Z4214,Z567,Z567⟩,⟨Z1588,Z5023,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R (R Z5854 u112 112) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3143 109),(R (R Z7683 u24 24) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z908 u26 26),Z4554,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1850,Z5281,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6739 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z4586,Z972,Z972⟩,⟨Z1885,(R Z5352 u93 93),Z1885,Z1885⟩,⟨Z2637,(R Z6853 u94 94),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1159,Z4816,Z1159,Z1159⟩,⟨Z2050,Z5550,Z2050,Z2050⟩,⟨Z2783,(R (R Z7203 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z4963 u124 124),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u107 Z2226 107),Z5766,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R (R Z7573 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z696 14),(R Z4294 u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1625,Z5046,Z1625,Z1625⟩,⟨(R u109 Z2363 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u94 94),(R (R Z7795 u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1017 92),(R Z4674 u112 112),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1943,Z5389,Z1943,Z1943⟩,⟨(R Z2676 u124 124),(R Z6950 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨Z1188,(R Z4871 u112 112),Z1188,Z1188⟩,⟨Z2066,(R Z5667 u112 112),Z2066,Z2066⟩,⟨Z2817,(R (R Z7399 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z459,Z4076,Z459,Z459⟩,⟨Z1489,Z4995,Z1489,Z1489⟩,⟨(R u43 Z2243 43),(R Z5782 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R (R Z7638 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z783 16),Z4382,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1756,(R Z5205 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3252⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z1065,(R Z4728 u124 124),Z1065,Z1065⟩,⟨Z1979,(R Z5460 u93 93),Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z324,Z3847,Z324,Z324⟩,⟨(R u90 Z1284 90),Z4929,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2099 u112 112),(R Z5710 u93 93),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2837,(R Z7453 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u43 Z531 43),(R Z4103 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1576,(R Z5011 u93 93),Z1576,Z1576⟩,⟨(R u45 Z2306 45),Z5819,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7668 u24 24) u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4504 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1793 43),(R Z5266 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2528 49),(R Z6585 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3317⟩⟩,⟨⟨⟨Z179,Z3707,Z179,Z179⟩,⟨Z1113,Z4750,Z1113,Z1113⟩,⟨Z1996,(R (R Z5500 u112 112) u124 124),Z1996,Z1996⟩,⟨Z2763,(R Z7035 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨(R Z1381 u28 28),Z4946,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2203,(R (R Z5745 u93 93) u112 112),Z2203,Z2203⟩,⟨Z2872,Z7514,Z2872,Z2872⟩⟩,⟨⟨(R u92 Z605 92),Z4224,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1592,Z5028,Z1592,Z1592⟩,⟨(R u109 Z2326 109),(R (R Z5863 u112 112) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,(R Z7697 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u90 Z923 90),Z4562,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1858,Z5291,Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35662 ok35662)
