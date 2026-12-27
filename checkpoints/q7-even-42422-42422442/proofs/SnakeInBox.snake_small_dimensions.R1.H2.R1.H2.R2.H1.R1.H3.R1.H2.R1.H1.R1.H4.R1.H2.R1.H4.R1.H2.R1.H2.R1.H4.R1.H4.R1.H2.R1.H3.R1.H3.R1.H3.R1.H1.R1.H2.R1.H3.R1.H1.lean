import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 95665565057048) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 7600977391653600460852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 140750642249788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261177481) (lf 112161125400600) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308920467) (lf 1144052852273938456) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 140752454746120) (lf 121510330671253) (lf 121510330671253)) (lf 1153054011731837160)) (node (node (lf 114358941237384) (lf 107215269396544) (lf 114358941237384) (lf 114358941237384)) (node (lf 68723839311925) (lf 927841584031383580) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056395) (lf 90169885884436) (lf 2056395) (lf 2056395)) (lf 2072827)) (node (node (lf 6509813789) (lf 900799096754339856) (lf 6509813789) (lf 6509813789)) (node (lf 117111747289221) (lf 7084369466302363254814) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 17181229094) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 927841584031383576) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 1135007169977778230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1153051262549065832) (lf 1957999) (lf 1957999))) (node (node (lf 11611021451) (lf 107212987154460) (lf 11611021451) (lf 11611021451)) (node (lf 16443154611) (lf 774711497837576220) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038938879508502) (lf 14161576004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 64329148440629)) (node (node (lf 83418980840616371656237060) (lf 138551552344160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738356146207) (lf 918844280247222300) (lf 35738356146207) (lf 35738356146207)) (node (lf 16980353237) (lf 801722101559345172) (lf 16980353237) (lf 16980353237)) (lf 141304224719085)) (node (node (lf 6510092305) (lf 113254932381720) (lf 6510092305) (lf 6510092305)) (node (lf 44535120453701) (lf 954849988864278558) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 17181261866) (lf 15503777959) (lf 15503777959)) (lf 3457327))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 927851479636181016) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 1144019866924875840) (lf 62128917192777) (lf 62128917192777)) (lf 132507191861423)) (node (node (lf 81605370723245044590043146) (lf 13087014940) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12819292327) (lf 927836086473162780) (lf 12819292327) (lf 12819292327)) (node (lf 1777753) (lf 129757338239036) (lf 1777753) (lf 1777753)) (lf 1135041812513980628)) (node (node (lf 12282224791) (lf 954842291477086224) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 113257751363612) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 93469494558756) (lf 1892581) (lf 1892581)) (lf 141304358985967)) (node (node (lf 99517413531813) (lf 954849988058529816) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906121) (lf 783720899605282860) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 129755123646526) (lf 132506789159081) (lf 132506789159081)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 10938974232) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 1135020364117164056) (lf 131404458746023) (lf 131404458746023)) (node (lf 1080978823360118928) (lf 9372081008709192351820) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129856913489)) (node (node (lf 113811198697607) (lf 900827139535339566) (lf 113811198697607) (lf 113811198697607)) (node (lf 12215287976) (lf 1135002771930857500) (lf 12215287976) (lf 12215287976)) (node (lf 680011) (lf 134149546344456) (lf 680011) (lf 680011)) (lf 16577781943)) (node (node (lf 4093878293) (lf 1080943082922541072) (lf 4093878293) (lf 4093878293)) (node (lf 17181450430) (lf 139646433427484) (lf 17181450430) (lf 17181450430)) (node (lf 1876069) (lf 140748494700580) (lf 1876069) (lf 1876069)) (lf 3162371)) (node (node (lf 127005338443943) (lf 1134999473395925016) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947140) (lf 8855301942174068244526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 130857722298476) (lf 16040943787) (lf 16040943787)) (lf 3490127)))) (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 11342749833) (lf 864790088797028376) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465414) (lf 9298113875234985246772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 1099005860212703292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900812293645844612) (lf 116559171977240) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538661834773) (lf 810734797835190300) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 950363984912433172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011597586640)) (node (node (lf 10403094675) (lf 927853686511222860) (lf 10403094675) (lf 10403094675)) (node (lf 33538661785629) (lf 100063611633692) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 9002749779680795328532) (lf 1810525) (lf 1810525)) (lf 2056435)) (node (node (lf 4362330129) (lf 79172891050000) (lf 4362330129) (lf 4362330129)) (node (lf 8412670170696942895236) (lf 7527136360068471586846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 140748628918310) (lf 7449944167) (lf 7449944167)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 100063611633688) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434573) (lf 7600959383852160712768) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574767)) (node (node (lf 13758505093) (lf 107214061027356) (lf 13758505093) (lf 13758505093)) (node (lf 16443154581) (lf 918826688060915740) (lf 16443154581) (lf 16443154581)) (node (lf 2023641) (lf 15570985064) (lf 2023641) (lf 2023641)) (lf 66528306044981)) (node (node (lf 116558232961156) (lf 1144052856904466556) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672815) (lf 1080973869248479260) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 1044916484390223892) (lf 778319) (lf 778319)) (lf 9445872513900345131228)) (node (node (lf 417827) (lf 8053293080) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1144001175227203614) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 127555295051826) (lf 66527500754985) (lf 66527500754985)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 34637770711055) (lf 1135017065582231576) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858317001) (lf 927851480844189768) (lf 114912858317001) (lf 114912858317001)) (lf 140203773452463)) (node (node (lf 113809185431691) (lf 138546786885660) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577388711) (lf 94566053412892) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 7231862342004387381256) (lf 5973385241) (lf 5973385241)) (lf 9298262528114529304756)) (node (node (lf 1677893641) (lf 1134986279256260624) (lf 1677893641) (lf 1677893641)) (node (lf 12819226783) (lf 1080980466318344220) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 114360215797796) (lf 1876131) (lf 1876131)) (lf 9445881521099733975230)) (node (node (lf 99517413499013) (lf 1134993975837704216) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262138234951729288) (lf 918828888426643500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 127556503011396) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 107212987154456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 116556286296088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1745107) (lf 1135020364117311566) (lf 1745107) (lf 1745107)) (lf 1657386792662138960)) (node (node (lf 7600842263877932630150) (lf 1144021519413788718) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819259547) (lf 900818886352863260) (lf 12819259547) (lf 12819259547)) (node (lf 104576584825608356753915930) (lf 1044909887320457224) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988264583256)) (node (node (lf 86441664369572064459407374) (lf 6198817656675055681552) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 7084306415907579953182) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1153049058962374692) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 127005338427527) (lf 819749693805658136) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124504285802504260) (lf 1080959575597514798) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941613) (lf 17181818990) (lf 1941613) (lf 1941613)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 954862082686615576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644899552838074382) (lf 1144013269855109172) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 140753461166140) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9814001136677396004875) (lf 131954482479128) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 64324987412501) (lf 918821190502694940) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 140752454975524) (lf 729171) (lf 729171)) (lf 16443662515)) (node (node (lf 7748434236364146507923) (lf 116559172075604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658630518499183001628) (lf 918839882200645660) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6510321693) (lf 1153012774004375572) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675347548)) (node (node (lf 4362313753) (lf 92361661317144) (lf 4362313753) (lf 4362313753)) (node (lf 98531217785703672605851654) (lf 9371810767442782191646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1153055656166457382) (lf 6912794663) (lf 6912794663)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 918839882200645656) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523123217) (lf 918839883542921280) (lf 44535523123217) (lf 44535523123217)) (lf 140203907735787)) (node (node (lf 112159850840196) (lf 107214597963804) (lf 112159850840196) (lf 112159850840196)) (node (lf 34638307680295) (lf 92367030124572) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 15973638254) (lf 1728663) (lf 1728663)) (lf 112434676543674628493180980)) (node (node (lf 1237015) (lf 774698303697911824) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 112156629106716) (lf 12953575607) (lf 12953575607)) (node (lf 2089183) (lf 8781505944386189901844) (lf 2089183) (lf 2089183)) (lf 1139548161054703836)) (node (node (lf 1466531) (lf 774706000279355416) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 783718700582027304) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 13959299132) (lf 66527500509225) (lf 66527500509225)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 1080976068271767576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912858284177) (lf 1144024264971386952) (lf 114912858284177) (lf 114912858284177)) (lf 9372026984762366017710)) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653868811560468630) (lf 819750793317302300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 7231889363602151653384) (lf 8120901705) (lf 8120901705)) (lf 8523817079)) (node (node (lf 1946378259) (lf 774698303697944592) (lf 1946378259) (lf 1946378259)) (node (lf 140200551833775) (lf 131948912312348) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892515) (lf 134151425392676) (lf 1892515) (lf 1892515)) (lf 141304359002353)) (node (node (lf 8412526037914533249156) (lf 864783491727163416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214667) (lf 1135001672419639340) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 127557308317776) (lf 7449976939) (lf 7449976939)) (lf 3457353))) (node (node (node (lf 79791760605869319544422404) (lf 95668450738200) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11289650596080848748562) (lf 8053850136) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1744981) (lf 1144030862041153620) (lf 1744981) (lf 1744981)) (lf 132507192107217)) (node (node (lf 1187857) (lf 954870335466537012) (lf 1187857) (lf 1187857)) (node (lf 16845791403) (lf 98962489376796) (lf 16845791403) (lf 16845791403)) (node (lf 2056413) (lf 1153051256106614792) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 999886538786652302) (lf 756683908678221840) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 6715398556030482104350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 93469628776486) (lf 6778560549) (lf 6778560549)) (lf 3293449)) (node (node (lf 8486322021408760414342) (lf 1144008871808172056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906480331) (lf 7527091336166825705524) (lf 15906480331) (lf 15906480331)) (node (lf 62129722466349) (lf 1153049059901898802) (lf 62129722466349) (lf 62129722466349)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 10994736873683535806474) (lf 1135006070465789976) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297862) (lf 954863183003811894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 1153051260133146692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1663115) (lf 13087211544) (lf 1663115) (lf 1663115)) (node (lf 64324987297813) (lf 1080950779503951900) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 14966734898) (lf 729111) (lf 729111)) (lf 9224480056519836713138)) (node (node (lf 46730922074117) (lf 131952334995552) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564735) (lf 1080969471201902620) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 127553281785876) (lf 8389369933) (lf 8389369933)) (lf 14020088509751603462204)) (node (node (lf 6510092317) (lf 100059182235672) (lf 6510092317) (lf 6510092317)) (node (lf 15503843527) (lf 918821193455861790) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 127554758180906) (lf 15638257831) (lf 15638257831)) (lf 3457321))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 15906218149) (lf 1080969471201902616) (lf 15906218149) (lf 15906218149)) (node (lf 62127843418185) (lf 954868680561950784) (lf 62127843418185) (lf 62127843418185)) (lf 132507192058063)) (node (node (lf 112161729937540) (lf 113262784528412) (lf 112161729937540) (lf 112161729937540)) (node (lf 12819292339) (lf 819749693805658140) (lf 12819292339) (lf 12819292339)) (node (lf 2023623) (lf 2097363) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 3691175943) (lf 864770297587499024) (lf 3691175943) (lf 3691175943)) (node (lf 106115691372703) (lf 1144026463994478620) (lf 106115691372703) (lf 106115691372703)) (node (lf 876645) (lf 1153052356423565332) (lf 876645) (lf 876645)) (lf 14093884496544902398014)) (node (node (lf 88255274414894044227608610) (lf 864777994168942616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 119311039013061) (lf 1080956277062631464) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108608430249) (lf 16375513148) (lf 128108608430249) (lf 128108608430249)) (lf 3211583))) (node (node (node (lf 10134560903) (lf 107212047613968) (lf 10134560903) (lf 10134560903)) (node (lf 105015105904783) (lf 954876376337989656) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579089) (lf 1080976068271931468) (lf 132505178579089) (lf 132505178579089)) (lf 9372022478413690945710)) (node (node (lf 113810124955787) (lf 89620801847326) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953493673) (lf 954858784151683100) (lf 12953493673) (lf 12953493673)) (node (lf 778333) (lf 107761266884616) (lf 778333) (lf 778333)) (lf 17114783987)) (node (node (lf 1302683) (lf 864770297587531792) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 131949449314332) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1153019372147982372) (lf 1990851) (lf 1990851)) (lf 141304291885296)) (node (node (lf 30239724199943) (lf 954855485616750616) (lf 30239724199943) (lf 30239724199943)) (node (lf 15772278987) (lf 9371765740242601426990) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 3490125))) (node (node (node (lf 110510650499207) (lf 100066497314840) (lf 110510650499207) (lf 110510650499207)) (node (lf 12148170899) (lf 1135039055815114776) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 138546787582048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419347177)) (node (node (lf 9731956873) (lf 107214598307894) (lf 9731956873) (lf 9731956873)) (node (lf 137451705548954) (lf 1144013269854748700) (lf 137451705548954) (lf 137451705548954)) (node (lf 1826971) (lf 9529950222) (lf 1826971) (lf 1826971)) (lf 8523833451)) (node (node (lf 8191210140077751713934) (lf 7527082309176361648144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 7084360459103108497438) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 114360350015526) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 57727112241189) (lf 927837185984806936) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906513101) (lf 864790090944610356) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091627) (lf 1098982770468175932) (lf 139104396091627) (lf 139104396091627)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 11342766217) (lf 1135002771930857496) (lf 11342766217) (lf 11342766217)) (node (lf 61028331806795) (lf 918833286473154612) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091621) (lf 1044949469739221052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 756683911430455428) (lf 112163272884248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8929043885775664726162) (lf 756691601501437980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 14966439950) (lf 134705007206549) (lf 134705007206549)) (lf 1085498367919587536)) (node (node (lf 3422724115) (lf 918844288233209928) (lf 3422724115) (lf 3422724115)) (node (lf 35738221912093) (lf 954863182198259740) (lf 35738221912093) (lf 35738221912093)) (node (lf 1663131) (lf 6567779561946705330196) (lf 1663131) (lf 1663131)) (lf 17114816755)) (node (node (lf 2080579601) (lf 918813495263854608) (lf 2080579601) (lf 2080579601)) (node (lf 125908377182341) (lf 819742000042917918) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 855775192826740774) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 954863182198259736) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 1144014369366736950) (lf 1712209) (lf 1712209)) (node (lf 69826572574827) (lf 1153055660595642472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13758505099) (lf 107213658325020) (lf 13758505099) (lf 13758505099)) (node (lf 134702322573477) (lf 783718697226534940) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 14966882372) (lf 1777875) (lf 1777875)) (lf 68727597867109)) (node (node (lf 117110136283283) (lf 139648916504672) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956079) (lf 927851479636181020) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353229) (lf 9002812830075578630164) (lf 16980353229) (lf 16980353229)) (lf 141304224719069)) (node (node (lf 303139) (lf 116553869918232) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1080950779504492574) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1098971775351881770) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 61026049810471) (lf 109957605818392) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 7600977402648716738632) (lf 53331750363153) (lf 53331750363153)) (lf 140203773485263)) (node (node (lf 81605370723245044590043142) (lf 131952334995484) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12819292311) (lf 954857684640038940) (lf 12819292311) (lf 12819292311)) (node (lf 6510288981) (lf 140753059438696) (lf 6510288981) (lf 6510288981)) (lf 1135041812513980596)) (node (node (lf 12282159239) (lf 79171279847440) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 1135020364117164060) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 11006345252) (lf 1925349) (lf 1925349)) (lf 141304358953151)) (node (node (lf 95119098552453) (lf 86867861291032) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443769540) (lf 810742497369554988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 130854635290686) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 4496523288) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 1144027563506122776) (lf 131403384938639) (lf 131403384938639)) (node (lf 1080978823360086160) (lf 954876377143345230) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 62129722695761)) (node (node (lf 113811198828687) (lf 95668451147822) (lf 113811198828687) (lf 113811198828687)) (node (lf 12886393000) (lf 1144009971319816220) (lf 12886393000) (lf 12886393000)) (node (lf 1007699) (lf 17180983304) (lf 1007699) (lf 1007699)) (lf 1144050111280365750)) (node (node (lf 10478164998020038606868) (lf 79172890492944) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 565315) (lf 1144052852273938460) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8707718976887310499876) (lf 7315726437) (lf 7315726437)) (lf 3195139)) (node (node (lf 100616656707719) (lf 1144006672784883736) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493458500) (lf 9371810776238875213870) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250155) (lf 134156257230956) (lf 16846250155) (lf 16846250155)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 900818886352863256) (lf 15637749925) (lf 15637749925)) (node (lf 100948774286038799349235726) (lf 1080962874132398132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 140753058463804) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900812294115631238) (lf 116561319460888) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64325524299827) (lf 819741997224149020) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 1004407180440879124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679219)) (node (node (lf 12013707411) (lf 954875284275494988) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810925) (lf 1135007169977434140) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321749) (lf 1153011674492731412) (lf 6510321749) (lf 6510321749)) (lf 2056427)) (node (node (lf 6509813777) (lf 1134986279256850448) (lf 6509813777) (lf 6509813777)) (node (lf 8412670172895966150788) (lf 7822284265248361283614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 8781505954281794551846) (lf 7047274567) (lf 7047274567)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 1135007169977434136) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523155985) (lf 900825485033406528) (lf 44535523155985) (lf 44535523155985)) (lf 62129856700463)) (node (node (lf 13758734481) (lf 98966985670684) (lf 13758734481) (lf 13758734481)) (node (lf 134702322458773) (lf 954855485616750620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 15571083368) (lf 1777815) (lf 1777815)) (lf 66528305913909)) (node (node (lf 116560313360530) (lf 79166716444688) (lf 116560313360530) (lf 116560313360530)) (node (lf 69823216672799) (lf 1135017065582231580) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 1062930883168141332) (lf 1040479) (lf 1040479)) (lf 1153060609606975724)) (node (node (lf 1351843) (lf 138546786828312) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 9298239963929923944478) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 129754318340146) (lf 66528037642313) (lf 66528037642313)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 61027123585063) (lf 927853678659469336) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595533) (lf 8855365006862502707272) (lf 132505178595533) (lf 132505178595533)) (lf 131407143362735)) (node (node (lf 87420906365063) (lf 138546787147804) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642841239) (lf 1135001672419213340) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 9002749773083725561864) (lf 6510288969) (lf 6510288969)) (lf 1135041811574325428)) (node (node (lf 10330573011789929414664) (lf 1143993478645219344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325167) (lf 116556286296092) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 127554355527716) (lf 1925351) (lf 1925351)) (lf 9445881521099197104318)) (node (node (lf 6641602578041397330052) (lf 1144001175226662936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769480) (lf 954857685445673004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110232232) (lf 129755526299716) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211591))) (node (node (node (lf 1122313) (lf 92369915805720) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 1135023662652096536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728707) (lf 1080980466318442580) (lf 1728707) (lf 1728707)) (lf 1657386792527921232)) (node (node (lf 7600842271574581174410) (lf 819754091852234787) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819194011) (lf 918833285130780700) (lf 12819194011) (lf 12819194011)) (node (lf 1827037) (lf 1062924286098374664) (lf 1827037) (lf 1827037)) (lf 13872496543863466164312)) (node (node (lf 87421577519247) (lf 7084261372214724771856) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663171) (lf 756691605259616286) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1153051257985663012) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 6715398561535624495238) (lf 864785690750451736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027432139) (lf 95665565466670) (lf 14027432139) (lf 14027432139)) (node (lf 68726792478797) (lf 17181868148) (lf 68726792478797) (lf 68726792478797)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 98962489376792) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 864791190456238134) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127393965) (lf 140753863868476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171595) (lf 8053350424) (lf 1171595) (lf 1171595)) (node (lf 33538661720085) (lf 927828389891653660) (lf 33538661720085) (lf 33538661720085)) (node (lf 778329) (lf 14966636582) (lf 778329) (lf 778329)) (lf 16846348531)) (node (node (lf 1220629) (lf 116561319559252) (lf 1220629) (lf 1220629)) (node (lf 11658900736126696718380) (lf 927847081589604380) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6241820749) (lf 93468420816916) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347516)) (node (node (lf 6509797401) (lf 94560953008152) (lf 6509797401) (lf 6509797401)) (node (lf 13893181639) (lf 900806793335734302) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 11408998442) (lf 16040927463) (lf 16040927463)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 927847081589604376) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192783) (lf 927847082797678656) (lf 62128917192783) (lf 62128917192783)) (lf 132507192090831)) (node (node (lf 918828891648376964) (lf 105564055535644) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 11437512784544503578646) (lf 1134999473395925020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 15973736558) (lf 1827015) (lf 1827015)) (lf 139104664576213)) (node (node (lf 2080579607) (lf 783705503086870544) (lf 2080579607) (lf 2080579607)) (node (lf 12953575599) (lf 1080976068271767580) (lf 12953575599) (lf 12953575599)) (node (lf 1826975) (lf 9003056024455457079316) (lf 1826975) (lf 1826975)) (lf 1153060609204256988)) (node (node (lf 29140078370853) (lf 783713199668314136) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 864783493874843688) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 15570108476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244349))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 105015105904807) (lf 112158239719448) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178595473) (lf 927853679867445324) (lf 132505178595473) (lf 132505178595473)) (lf 8855513644349823500462)) (node (node (lf 113810124972175) (lf 864780749256523806) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953510069) (lf 864786790262095900) (lf 12953510069) (lf 12953510069)) (node (lf 5973286937) (lf 1153014972222357512) (lf 5973286937) (lf 5973286937)) (lf 8121147495)) (node (node (lf 1946378251) (lf 783705503086903312) (lf 1946378251) (lf 1946378251)) (node (lf 140200551833759) (lf 8053850140) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 17181212708) (lf 1990891) (lf 1990891)) (lf 141304359002305)) (node (node (lf 8412526040113556504708) (lf 900812289282998296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1144008871808598060) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 129756331606096) (lf 7449960491) (lf 7449960491)) (lf 3375437))) (node (node (node (lf 79791760605869320014209030) (lf 107214061027352) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11289920813158069854242) (lf 138546787385368) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 64327135043605) (lf 131949449314400) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363561)) (node (node (lf 1140973577) (lf 98966986031156) (lf 1140973577) (lf 1140973577)) (node (lf 104465551409306) (lf 1080962874132037660) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810587) (lf 1153052355618258952) (lf 1810587) (lf 1810587)) (lf 8523849851)) (node (node (lf 999903581552459926) (lf 774698307187736592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 7084333437505344225310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 97867675353126) (lf 15906709733) (lf 15906709733)) (lf 3358987)) (node (node (lf 8486322024707295297670) (lf 810743593928343576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 819754094670823476) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429613) (lf 1153055656971763762) (lf 68726792429613) (lf 68726792429613)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1144013269854748696) (lf 11745468587) (lf 11745468587)) (node (lf 8191291231262545068174) (lf 9371900852629469298742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 8707908152260916215888) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 138549404860440) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764785684) (lf 86869471903772) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974919) (lf 1728572) (lf 974919) (lf 974919)) (lf 2007157)) (node (node (lf 46732801155093) (lf 10939727968) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356211759) (lf 105561169854492) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241755165) (lf 129752305074196) (lf 6241755165) (lf 6241755165)) (lf 141304224768245)) (node (node (lf 4362280977) (lf 105557411463192) (lf 4362280977) (lf 4362280977)) (node (lf 13893165191) (lf 9298077834343338311710) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 129753781469226) (lf 16040911047) (lf 16040911047)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 129753983303844) (lf 105561169854488) (lf 129753983303844) (lf 129753983303844)) (node (lf 62128917192781) (lf 1080969471202164800) (lf 62128917192781) (lf 62128917192781)) (lf 132507192058031)) (node (node (lf 1171471) (lf 116559171977244) (lf 1171471) (lf 1171471)) (node (lf 12282388647) (lf 864785690750451740) (lf 12282388647) (lf 12282388647)) (node (lf 1630359) (lf 2097375) (lf 1630359) (lf 1630359)) (lf 139104664461493)) (node (node (lf 10671546515) (lf 900799095143333904) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 954876376337989660) (lf 140200686117047) (lf 140200686117047)) (node (lf 876647) (lf 1153055654958497812) (lf 876647) (lf 876647)) (lf 14093884496544365527102)) (node (node (lf 88255274378863047984037892) (lf 900806791724777496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 92367030583336) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 2097212) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 878294295977984016) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746027) (lf 113256140750872) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178546321) (lf 112158239883340) (lf 132505178546321) (lf 132505178546321)) (lf 1974385)) (node (node (lf 113811198697611) (lf 878297596123529256) (lf 113811198697611) (lf 113811198697611)) (node (lf 105565331554472) (lf 95663954444316) (lf 105565331554472) (lf 105565331554472)) (node (lf 761939) (lf 114358336749576) (lf 761939) (lf 761939)) (lf 16577880247)) (node (node (lf 1269907) (lf 900799095143366672) (lf 1269907) (lf 1269907)) (node (lf 4362592317) (lf 1135039055815114780) (lf 4362592317) (lf 4362592317)) (node (lf 1990819) (lf 936838887815741476) (lf 1990819) (lf 1990819)) (lf 141304291885248)) (node (node (lf 88859811084653856798556166) (lf 92365419511832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 7527136368864564609070) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 92918464454789) (lf 107214597963800) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308936883) (lf 1144046255204073496) (lf 16308936883) (lf 16308936883)) (node (lf 102762974708232082422267924) (lf 139646433427552) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 132507057856721)) (node (node (lf 14026940559) (lf 1144021519950659638) (lf 14026940559) (lf 14026940559)) (node (lf 137450900242586) (lf 864791188308672540) (lf 137450900242586) (lf 137450900242586)) (node (lf 1728715) (lf 129751902421006) (lf 1728715) (lf 1728715)) (lf 17114833147)) (node (node (lf 2080612377) (lf 810727104206766096) (lf 2080612377) (lf 2080612377)) (node (lf 125908377215173) (lf 7527082316872943042590) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 57727112241161) (lf 954858784151683096) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 9298023803242437673012) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873101) (lf 936856480001851452) (lf 132507057873101) (lf 132507057873101)) (lf 3375457))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 1144009971319816216) (lf 15637749927) (lf 15637749927)) (node (lf 61028331806791) (lf 927840485727911988) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823949) (lf 140751447654460) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900799099506311300) (lf 113260637044760) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 774706000279355420) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 14161182740) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837136)) (node (node (lf 82814444134824463330082835) (lf 927851487487967304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723839311917) (lf 100062001020956) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056347) (lf 738671706776043540) (lf 2056347) (lf 2056347)) (lf 17114816747)) (node (node (lf 4362330137) (lf 954842292282884112) (lf 4362330137) (lf 4362330137)) (node (lf 7822338331541218279556) (lf 9371765731446508404766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 882796790993616934) (lf 15369543845) (lf 15369543845)) (lf 3522845))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 100062001020952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 9372080996614564446262) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574823)) (node (node (lf 13758734475) (lf 94568939094044) (lf 13758734475) (lf 13758734475)) (node (lf 12148056213) (lf 864783491727163420) (lf 12148056213) (lf 12148056213)) (node (lf 1827033) (lf 14161674320) (lf 1827033) (lf 1827033)) (lf 68727597867093)) (node (node (lf 117110136283269) (lf 139651063988320) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956063) (lf 954873077803057180) (lf 69823350956063) (lf 69823350956063)) (node (lf 138553297895628) (lf 1153019371074240532) (lf 138553297895628) (lf 138553297895628)) (lf 141304224653533)) (node (node (lf 319523) (lf 6442680344) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 86869472444446) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1153049059365027882) (lf 1908841) (lf 1908841)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 61027123585067) (lf 1080973869248479256) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192721) (lf 918844281589432392) (lf 62128917192721) (lf 62128917192721)) (lf 140203773485231)) (node (node (lf 87420906365067) (lf 10939727900) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577454263) (lf 94564442800156) (lf 16577454263) (lf 16577454263)) (node (lf 5973385289) (lf 90169080578056) (lf 5973385289) (lf 5973385289)) (lf 1135041812513849524)) (node (node (lf 1677910037) (lf 1080943082922508304) (lf 1677910037) (lf 1677910037)) (node (lf 12819292319) (lf 1144027563506122780) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 104464611000356) (lf 1990885) (lf 1990885)) (lf 141304358887615)) (node (node (lf 99517145063557) (lf 1080950779503951896) (lf 99517145063557) (lf 99517145063557)) (node (lf 7969930299079227113608) (lf 819749696624312364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461608) (lf 134153170223166) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 13086457880) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 116554675683352) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080978823225868432) (lf 1080977167783559246) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 13577312605488510992464)) (node (node (lf 6420178585566483398790) (lf 107214061436974) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12886376616) (lf 819754091852234780) (lf 12886376616) (lf 12886376616)) (node (lf 1007691) (lf 882780298319200264) (lf 1007691) (lf 1007691)) (lf 13872496543863466164312)) (node (node (lf 1302559) (lf 1134986279256293392) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 6420223629252828135454) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 8781505953182282924068) (lf 7852597349) (lf 7852597349)) (lf 3252619)) (node (node (lf 127005875314855) (lf 783720896249823256) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124504285802504266) (lf 918829987938271278) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15772246187) (lf 17181802604) (lf 15772246187) (lf 15772246187)) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 918833285130780696) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 98964100350004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 1099008059235991612) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 900812294115631236) (lf 10939531288) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 29140480991253) (lf 864777994168942620) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 14161313828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577896691)) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810909) (lf 1144014369366392860) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321741) (lf 91269397528596) (lf 6510321741) (lf 6510321741)) (lf 2072701)) (node (node (lf 6510092319) (lf 1143993478645809168) (lf 6510092319) (lf 6510092319)) (node (lf 1630279) (lf 864777996316704798) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1153051258119880742) (lf 7047274535) (lf 7047274535)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 1144014369366392856) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 8855337980866691924032) (lf 53331750412361) (lf 53331750412361)) (lf 69826438094895)) (node (node (lf 13758734469) (lf 107214463729692) (lf 13758734469) (lf 13758734469)) (node (lf 1098977826827436180) (lf 92365419511836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 15839420524) (lf 1728711) (lf 1728711)) (lf 68727329169461)) (node (node (lf 954862087049461892) (lf 711647907975200784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216607263) (lf 927853678659469340) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 1098959680723976212) (lf 778271) (lf 778271)) (lf 1153060609606975708)) (node (node (lf 1368227) (lf 139646432673816) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 774711501327269928) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 12751192124) (lf 66528037642281) (lf 66528037642281)) (lf 3473719))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 954875276826345496) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858316945) (lf 1080973869248675912) (lf 114912858316945) (lf 114912858316945)) (lf 140203773255855)) (node (node (lf 96216999387271) (lf 139648916504604) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802505322675) (lf 1144008871808172060) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120967257) (lf 91268592222216) (lf 8120967257) (lf 8120967257)) (lf 2023543)) (node (node (lf 1269787) (lf 711647907975233552) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 1135023662652096540) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 129753378816036) (lf 1990887) (lf 1990887)) (lf 9445881518900173848766)) (node (node (lf 8412526040113757855906) (lf 774711497837576216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443753096) (lf 1080958476085887020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992018976014504) (lf 134153572876356) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 107213658325016) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664227982) (lf 1144030862041055256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990867) (lf 116556286394452) (lf 1990867) (lf 1990867)) (lf 132507192107241)) (node (node (lf 7600842271574581174406) (lf 819754092724666420) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16845889707) (lf 927840484519739420) (lf 16845889707) (lf 16845889707)) (node (lf 1810643) (lf 140746615652360) (lf 1810643) (lf 1810643)) (lf 1693419988264484952)) (node (node (lf 105014032031887) (lf 711647912404434960) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 9371702681051725103134) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1153052357497307172) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 8486322024707362447522) (lf 94564442800152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130305886871749) (lf 1135002771931267118) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1098976173398392882) (lf 68727060930637) (lf 68727060930637)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 10994736874783114616866) (lf 1080962874132037656) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 131405666967695) (lf 918834385984782390) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167116) (lf 9003083069142965534782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269899) (lf 10939727896) (lf 1269899) (lf 1269899)) (node (lf 64325524299813) (lf 954849988058529820) (lf 64325524299813) (lf 64325524299813)) (node (lf 729159) (lf 14161362986) (lf 729159) (lf 729159)) (lf 16577880243)) (node (node (lf 29139004497941) (lf 1135023667417153620) (lf 29139004497941) (lf 29139004497941)) (node (lf 11658900736126696652828) (lf 954868679756480540) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 8389369941) (lf 9932603412) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675216444)) (node (node (lf 4362313745) (lf 95660598853656) (lf 4362313745) (lf 4362313745)) (node (lf 15503794375) (lf 918821191845249054) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 107763548586026) (lf 16577798375) (lf 16577798375)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 954868679756480536) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 8855365002464456196160) (lf 53331750412305) (lf 53331750412305)) (lf 132507192090799)) (node (node (lf 112161729937546) (lf 107215269134364) (lf 112161729937546) (lf 112161729937546)) (node (lf 11437512780695877238806) (lf 783720896249823260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023647) (lf 16376291444) (lf 2023647) (lf 2023647)) (lf 139104664576181)) (node (node (lf 3691192343) (lf 810727101253746704) (lf 3691192343) (lf 3691192343)) (node (lf 12953575583) (lf 112158239719452) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 1153049057888632852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 24741763391493) (lf 810734797835190296) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455614661) (lf 918826689403387944) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 15838576700) (lf 132506789404873) (lf 132506789404873)) (lf 3277117))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 1135019264605519896) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 8855365009061525962828) (lf 132505178579145) (lf 132505178579145)) (lf 9372026984762365821102)) (node (node (lf 113811198713999) (lf 89620801650718) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282405033) (lf 918829986595848220) (lf 12282405033) (lf 12282405033)) (node (lf 8120901657) (lf 9127297032) (lf 8120901657) (lf 8120901657)) (lf 8121147447)) (node (node (lf 10671579283) (lf 810727101253779472) (lf 10671579283) (lf 10671579283)) (node (lf 140200551768223) (lf 138546787385372) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925315) (lf 801730897652367396) (lf 1925315) (lf 1925315)) (lf 141304358904001)) (node (node (lf 1368103) (lf 918826688060915736) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 810743596881182766) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 130855843250256) (lf 16040960235) (lf 16040960235)) (lf 3391821))) (node (node (node (lf 79791760605869320014209028) (lf 98966985670680) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12282405043) (lf 139646433230872) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 1135039055815114848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192074449)) (node (node (lf 5435957263) (lf 107214464090164) (lf 5435957263) (lf 5435957263)) (node (lf 137451705614506) (lf 98964099989532) (lf 137451705614506) (lf 137451705614506)) (node (lf 1827019) (lf 1153055654153191432) (lf 1827019) (lf 1827019)) (lf 8389615723)) (node (node (lf 999903581552459918) (lf 783705506442493968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943859833552900) (lf 783713203023888414) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 11140562982) (lf 16443580645) (lf 16443580645)) (lf 3293455)) (node (node (lf 1384489) (lf 819750793317302296) (lf 1384489) (lf 1384489)) (node (lf 14027432133) (lf 8855256909476329340980) (lf 14027432133) (lf 14027432133)) (node (lf 68726792233005) (lf 1062953972912341052) (lf 68726792233005) (lf 68726792233005)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 864791188308672536) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125297806) (lf 1080963973644025910) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 1153055658985029712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 139648916504600) (lf 13624270987) (lf 13624270987)) (node (lf 12148170917) (lf 1134993975837704220) (lf 12148170917) (lf 12148170917)) (node (lf 581655) (lf 1826876) (lf 581655) (lf 581655)) (lf 68727597867123)) (node (node (lf 46732801187861) (lf 13087211616) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211743) (lf 1135012667535654940) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369885) (lf 134150351650836) (lf 8389369885) (lf 8389369885)) (lf 141304224768237)) (node (node (lf 6509764625) (lf 109955994845208) (lf 6509764625) (lf 6509764625)) (node (lf 15503777927) (lf 9371864810638310735902) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 130853293113386) (lf 16040911015) (lf 16040911015)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1135012667535654936) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 105561170116672) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735759)) (node (node (lf 43433863553039) (lf 116561319460892) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282388631) (lf 900814488306286620) (lf 12282388631) (lf 12282388631)) (node (lf 2023575) (lf 104459175182396) (lf 2023575) (lf 2023575)) (lf 139104664330421)) (node (node (lf 12282159251) (lf 918813493921251344) (lf 12282159251) (lf 12282159251)) (node (lf 106115691307167) (lf 113256140750876) (lf 106115691307167) (lf 106115691307167)) (node (lf 942187) (lf 6272640672762163413028) (lf 942187) (lf 942187)) (lf 14093884494345342271550)) (node (node (lf 88255274414891845003001860) (lf 918821190502694936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 1134999473396383784) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388457) (lf 107764890763326) (lf 132506789388457) (lf 132506789388457)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 107212048171024) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 1080977167783411736) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080978823360118984) (lf 1135019264605683788) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129856946281)) (node (node (lf 96217938911367) (lf 107213658783784) (lf 96217938911367) (lf 96217938911367)) (node (lf 105565331554472) (lf 1080959575597105180) (lf 105565331554472) (lf 105565331554472)) (node (lf 761931) (lf 127552476479496) (lf 761931) (lf 761931)) (lf 17114783975)) (node (node (lf 1269899) (lf 954842291477118992) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 1144046255204073500) (lf 175926223028284) (lf 175926223028284)) (node (lf 1597603) (lf 1044925280483246116) (lf 1597603) (lf 1597603)) (lf 141304291786944)) (node (node (lf 100617059377319) (lf 1080956277062172696) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634004080183119200394) (lf 7600923345159537033262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 134155988795496) (lf 16846282987) (lf 16846282987)) (lf 3440975))) (node (node (node (lf 110510650499205) (lf 105564055535640) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282388627) (lf 138546787581976) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 1144052852273938528) (lf 134704738771141) (lf 134704738771141)) (lf 141303419347153)) (node (node (lf 114908697059465) (lf 918839888039215168) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004372394033306) (lf 900819985864507420) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056403) (lf 134149948997646) (lf 2056403) (lf 2056403)) (lf 16980599027)) (node (node (lf 2080612369) (lf 819734303461523472) (lf 2080612369) (lf 2080612369)) (node (lf 117111478853765) (lf 810734800788160542) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933)) (lf 3375385)) (node (node (lf 57727112224777) (lf 95663954444312) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480325) (lf 7527172400960118521908) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639757) (lf 1044942872669356092) (lf 139104127639757) (lf 139104127639757)) (lf 3408225))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 819754091852234776) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 954862083492184116) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 1062977062656868412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7379454313395251101828) (lf 113262784528408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538661834789) (lf 783713199668314140) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 14966489108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731804368)) (node (node (lf 10134659219) (lf 109964249792584) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 1080963973643681820) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956932425629850) (lf 8560027921910960783380) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089211)) (node (node (lf 6509813785) (lf 1080943082923098128) (lf 6509813785) (lf 6509813785)) (node (lf 8412634141899923931268) (lf 7379562407478526738462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1098969576328626214) (lf 1892455) (lf 1892455)) (lf 3359007))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1080963973643681816) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 7527172407557188288576) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574799)) (node (node (lf 11611021445) (lf 95668450738204) (lf 11611021445) (lf 11611021445)) (node (lf 16443154597) (lf 900812289282998300) (lf 16443154597) (lf 16443154597)) (node (lf 1777863) (lf 14966980688) (lf 1777863) (lf 1777863)) (lf 68727597867061)) (node (node (lf 98966046916740) (lf 1144046259834699888) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307647519) (lf 109957605818396) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 855765297222090772) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 352291) (lf 131948911755288) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 1134993975838244894) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 11945869362) (lf 66528037642343) (lf 66528037642343)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 109959216431128) (lf 61026049810447) (lf 61026049810447)) (node (lf 101553901283135817486237712) (lf 8855355999663247949896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773452495)) (node (node (lf 96216999387275) (lf 13087211548) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282290327) (lf 1080958476085461020) (lf 12282290327) (lf 12282290327)) (node (lf 8120901717) (lf 738665109706276872) (lf 8120901717) (lf 8120901717)) (lf 1103514964915290292)) (node (node (lf 13745439023113) (lf 79172890460176) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 116554675683356) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 107763145932836) (lf 1876163) (lf 1876163)) (lf 9445881521099734106334)) (node (node (lf 125906229469349) (lf 86869471903768) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560226109437932765320) (lf 864785692898099244) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 114362363281476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 89620801110040) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 1080980466318344216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 696403) (lf 113257751511118) (lf 696403) (lf 696403)) (lf 1657386792662171752)) (node (node (lf 7600770206283894702214) (lf 1080971124630487086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819259563) (lf 864790088797028380) (lf 12819259563) (lf 12819259563)) (node (lf 1007643) (lf 936823494652952584) (lf 1007643) (lf 1007643)) (lf 1693419988264583272)) (node (node (lf 4228112399) (lf 1143993478645252112) (lf 4228112399) (lf 4228112399)) (node (lf 1614019) (lf 6715371534432717832222) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9003056033251550101540) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 127004935774343) (lf 810742494416699416) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285601153092) (lf 954858784957300782) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 134156391448686) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 15637749897) (lf 927840484519739416) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929432590) (lf 1135006070466150452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 140753326932028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885804043) (lf 13087014936) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 900806791724777500) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 14966620196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846332147)) (node (node (lf 12013756563) (lf 113262784675918) (lf 12013756563) (lf 12013756563)) (node (lf 68723570745373) (lf 900825483422728220) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389402717) (lf 747678906030800916) (lf 8389402717) (lf 8389402717)) (lf 68727329366077)) (node (node (lf 1946361873) (lf 86863432089624) (lf 1946361873) (lf 1946361873)) (node (lf 5302198343) (lf 864777997927317534) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 1153052357631524902) (lf 7449927719) (lf 7449927719)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 900825483422728216) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843434569) (lf 7600977398250670227520) (lf 62127843434569) (lf 62127843434569)) (lf 110620845065368920025317422)) (node (node (lf 94567664795780) (lf 100066497314844) (lf 94567664795780) (lf 94567664795780)) (node (lf 1499191) (lf 1080956277062172700) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 15839518828) (lf 2023635) (lf 2023635)) (lf 64328208916533)) (node (node (lf 116560313360516) (lf 756683904919994384) (lf 116560313360516) (lf 116560313360516)) (node (lf 11732417495893667069982) (lf 954875276826345500) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1827023) (lf 140747420958740) (lf 1827023) (lf 1827023)) (lf 1153060609606910172)) (node (node (lf 1400995) (lf 756691601501437976) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 6715398561528040243240) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 13153894460) (lf 62129453998121) (lf 62129453998121)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 112156629106712) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178595529) (lf 109959216627784) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762366017742)) (node (node (lf 113809185431687) (lf 139651063988252) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505322663) (lf 810743593928343580) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 93467615510536) (lf 6510288921) (lf 6510288921)) (lf 8121147507)) (node (node (lf 2080612379) (lf 756683904920027152) (lf 2080612379) (lf 2080612379)) (node (lf 105015642808479) (lf 1144030862041055260) (lf 105015642808479) (lf 105015642808479)) (node (lf 1892547) (lf 130852890460196) (lf 1892547) (lf 1892547)) (lf 9408965512754617893054)) (node (node (lf 8412490009117514285188) (lf 783718697226534936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 94566053838892) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 17181474884) (lf 1925227) (lf 1925227)) (lf 3424585))) (node (node (node (lf 79791760605864921497911300) (lf 94568939094040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 131948912312344) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1135023662652194900) (lf 1728659) (lf 1728659)) (lf 141303419363565)) (node (node (lf 7600842271574514024582) (lf 864790095440904244) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12013887643) (lf 954862082686615580) (lf 12013887643) (lf 12013887643)) (node (lf 1810635) (lf 8707745983091911983112) (lf 1810635) (lf 1810635)) (lf 1693419988130267224)) (node (node (lf 105014031999119) (lf 8855148803294062952464) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 774706003769131038) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 1153055656032239652) (lf 7852564517) (lf 7852564517)) (lf 3211529)) (node (node (lf 8486285992611741450374) (lf 1135001672419213336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980293) (lf 1144009971320225838) (lf 13758980293) (lf 13758980293)) (node (lf 68727060930605) (lf 140749434224690) (lf 68727060930605) (lf 68727060930605)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 98964099989528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 927841585239539766) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167084) (lf 9003056050843736145988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1400971) (lf 8053612568) (lf 1400971) (lf 1400971)) (node (lf 64325524299797) (lf 86867861291036) (lf 64325524299797) (lf 64325524299797)) (node (lf 974937) (lf 14966669354) (lf 974937) (lf 974937)) (lf 16846315699)) (node (node (lf 46731190542357) (lf 1144030866671910996) (lf 46731190542357) (lf 46731190542357)) (node (lf 11658900734476825231388) (lf 105559559241756) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6241820701) (lf 104463537258516) (lf 6241820701) (lf 6241820701)) (lf 14020088513050138345532)) (node (node (lf 6509797393) (lf 98959536390168) (lf 6509797393) (lf 6509797393)) (node (lf 13490512007) (lf 8855355976573503766558) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 114360618450986) (lf 15638257863) (lf 15638257863)) (lf 3211559))) (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 105559559241752) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 9371873836529263165504) (lf 53331750395977) (lf 53331750395977)) (lf 140203907735783)) (node (node (lf 112161729888388) (lf 112161125400604) (lf 112161729888388) (lf 112161729888388)) (node (lf 11437512784544503480342) (lf 810742494416699420) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826967) (lf 16376389748) (lf 1826967) (lf 1826967)) (lf 134706483601589)) (node (node (lf 3691241495) (lf 819734300642705424) (lf 3691241495) (lf 3691241495)) (node (lf 17114341567) (lf 1135019264605519900) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1153051256911921172) (lf 843877) (lf 843877)) (lf 14093884496544902529118)) (node (node (lf 88253503491431971867082756) (lf 819741997224149016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 954855486422417448) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 15972810812) (lf 132506789404841) (lf 132506789404841)) (lf 3326269))) (node (node (node (lf 9597689991) (lf 107212047581200) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 1144026463994478616) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724066449) (lf 954875277631717452) (lf 114912724066449) (lf 114912724066449)) (lf 9372026984762097385646)) (node (node (lf 96217938911371) (lf 107212987695134) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953510057) (lf 927837185984806940) (lf 12953510057) (lf 12953510057)) (node (lf 14564368585) (lf 104462731952136) (lf 14564368585) (lf 14564368585)) (lf 8523800631)) (node (node (lf 10671579275) (lf 819734300642738192) (lf 10671579275) (lf 10671579275)) (node (lf 9371810785588483047582) (lf 139646433230876) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925283) (lf 9002812838871671652388) (lf 1925283) (lf 1925283)) (lf 141304224686273)) (node (node (lf 30239724216359) (lf 927833887449874456) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980235) (lf 7084369475098456277038) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 17181573200) (lf 16846266603) (lf 16846266603)) (lf 3457357))) (node (node (node (lf 92918464454791) (lf 107214463729688) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617462112403) (lf 131949449314328) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762089264516544363790356) (lf 1144046255204073568) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419363537)) (node (node (lf 5435957257) (lf 1135014320561684532) (lf 5435957257) (lf 5435957257)) (node (lf 137451705614490) (lf 1135006070465789980) (lf 137451705614490) (lf 137451705614490)) (node (lf 2056415) (lf 93468018163726) (lf 2056415) (lf 2056415)) (lf 8523833459)) (node (node (lf 999903581552427150) (lf 6715425569931664982032) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747322053) (lf 9371729702649489375262) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 104464745218086) (lf 15638241477) (lf 15638241477)) (lf 3358995)) (node (node (lf 22542605918217) (lf 864786790262095896) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832771277) (lf 9371765743541136310324) (lf 14832771277) (lf 14832771277)) (node (lf 110016824881924623630630956) (lf 1071961172301299772) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 918834384642424856) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 100063611977782) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007367613317292) (lf 9003074085033454960744) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13624500363) (lf 89620801110044) (lf 13624500363) (lf 13624500363)) (node (lf 12148170901) (lf 1144001175226662940) (lf 12148170901) (lf 12148170901)) (node (lf 974871) (lf 14966833214) (lf 974871) (lf 974871)) (lf 66528306159669)) (node (node (lf 83418980840616371454885892) (lf 138549404860512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 69823350956087) (lf 1144019866924613660) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 17181081620) (lf 14832804045) (lf 14832804045)) (lf 139105067245805)) (node (node (lf 6510092313) (lf 112155286536216) (lf 6510092313) (lf 6510092313)) (node (lf 1646665) (lf 927828391100006430) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 134151828045866) (lf 16577781927) (lf 16577781927)) (lf 3457325))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 34637770743847) (lf 1144019866924613656) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418129) (lf 1135012667535917120) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735727)) (node (node (lf 43433863667727) (lf 10939531292) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577388723) (lf 918828887084204060) (lf 16577388723) (lf 16577388723)) (node (lf 9076798002143725928598) (lf 129749620514876) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134705544077493)) (node (node (lf 10671546503) (lf 927820693310210064) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117039) (lf 1080977167783411740) (lf 140200686117039) (lf 140200686117039)) (node (lf 106994141370981130044981282) (lf 91270471270436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 115457101795695841518534718)) (node (node (lf 88255274414894044026257412) (lf 927828389891653656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 1144006672785342504) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 127556100358206) (lf 128108474212521) (lf 128108474212521)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 2349039640) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 113257751363608) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 1144026463994642508) (lf 941365585509941392) (lf 941365585509941392)) (lf 62129856946257)) (node (node (lf 113810124955783) (lf 94568939520044) (lf 113810124955783) (lf 113810124955783)) (node (lf 12886393012) (lf 95665565057052) (lf 12886393012) (lf 12886393012)) (node (lf 1007709) (lf 129751499767816) (lf 1007709) (lf 1007709)) (lf 17114783927)) (node (node (lf 4093878299) (lf 79171279880208) (lf 4093878299) (lf 4093878299)) (node (lf 17248559295) (lf 138546787581980) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 1098968476816998436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304157569216)) (node (node (lf 96218610196615) (lf 92367030124568) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679437) (lf 864786792409727022) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 17181769832) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 110512261111941) (lf 107215269134360) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308953267) (lf 139646433427480) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 14966390792) (lf 134704738771093) (lf 134704738771093)) (lf 141303419314385)) (node (node (lf 14026940553) (lf 105564055797824) (lf 14026940553) (lf 14026940553)) (node (lf 35738221977645) (lf 918834384642424860) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728667) (lf 1098956382189092878) (lf 1728667) (lf 1728667)) (lf 16980599019)) (node (node (lf 4362330141) (lf 864770299735310352) (lf 4362330141) (lf 4362330141)) (node (lf 125908377247941) (lf 8855247890182446678046) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 134151559610406) (lf 15906676901) (lf 15906676901)) (lf 3424537)) (node (node (lf 1333122667058085896) (lf 1080959575597105176) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 15906611405) (lf 900818887963639860) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 1062957271447273532) (lf 139104127639725) (lf 139104127639725)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p27937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212c29588490e713b86299839308a23b827b1c6d50dd93d86054802888ef119c23b4487890e3b7c1bd861887670e3c1d94767905e20c4410400b80161fe43b34f5f8ae6157a756c5311d591fae40287ea8fb7212c3ed4f5d8b26193a76cc7011db13d6e01b80ae9eaf14ac3688f569da706bc7694f5986523d1a7abc6290cd21cf4767881c9ea314c47a84f558932125c15b4f5388ce131c08e86ab0a2e11e276fc4691dbd168623485a09ea31d4431f874a904720944114f4f8a46181c3944f4d8a461ca27a5c5ad0dd91e0e23485210d7a1e0a7a4c19916dd38a666b8d7703ee35123f0c5331c511ebe291872e8f5714ac3d787ab100a20c43f0884f081a139439f4f439e8a3d0a7a3c1d7056d3d160cc819113d91e8641287a09e872f1c4f5c19313d53d063038f3f8a461cc279ec6e91e5f3cbc41f4f3b89aa147423381170d4a11e479ccf250dd13ca623381171e513cde092812300513cd6299814102b205e2799c5210e613cc61e985069e4f14547934f2f908220b2793c6f30da2119c26386a51e4d3c4e29887531e253cb627884f305ed3cae2338f298d4a11e2760c5331d813ab61a38eac9e4f11e43f387eb10822014416884d108e1b9439b865d0e213c96720882c9d7f1b4475f4f2388ce0dbc23a4f218de63b1a78fc03701651ea642587a89e3b3b3c4154f1b871e1fbe42587ef09413c6636c86dd0abd3c5e13782b29e2b21443efc8250fbd3c4e37d87489e231af4290872c9e1f1a9c3744bad866e0d82550c51d08ce1a9438a816108f127365508bad03262732786c533069a38a2785c4d11e1316ac3764f078996110429a4f0581a638f2781c46d0a0d3c06229841e9dfb14cc77e4eff896a12f477ec3351c513bee06a8e3c9df314143964ef7852a356277ac2b31de720c43d5477f90621dfa778c841107e1c5a777c7010e593ae675c88489ddb14c41a087490a0a05ca775c7050e06157a774c03f024e3b9e00f80b69dcb11b43818698848f091c6db4ee38a621c1c1a6874e9dc3034c20d448b88d2122a76fc377090d3b762b98616900711a4243408d900a200a045c08b001a02322e3c5930ae6171a322c6450c92157a76dc27505e53b6613a82f69daf18c431b855e9dab14cc19c814102e5055e0ab80c502e11ec63df87b09d7b3af43f34ed38bb60892768c7fb1d9f212c4244ecd8e023b2e29186070e5d3b260ac85331c520bdc09d814105053b1e29586d706561ce2762c841107d3b0e4218ec308f11fa63f487151062210a761c8310fd13b061a281411c513afe29586f31d6e1ce441f8ebd908221323c5c8050f153aee401880510693ae642587bc9d6f1bcc38a41bb806a06ea2d0c51f06ee12222cfc5a10b3e12fa75ac5e10ca13ab638386df0e913a160d685a11d093aa601f80b68f0320143c0479d812e02ba3cac03f1c4e02ba05cc5750b8902d605a800f017114ee2c086c28a73174c123808f042d14de0288241034614e40ed85370a7606e47548eac8a73068c3ca8797107220ec3c6879d037214e4756481981ca017e02f84be8f6b20643da4eb3832e266a758c9db032e2642757c94f032625c2756c08f0482085a755c5071c4e0fbc05b4ea98f361e32753c1b105421a4414147c78ff21f1a752c5730c323a8e2a585c49d4302dc74fc3f107fe141a74ec39507953a6e5448997030e2bc274cc10b1d2f00fc0934e958b2a157a749c397005108562e982149d23068c2b7829503713a3e32d86149d1b196c2e24e8b89ae12fa744c5730b89171e33685c69d0f15ac2fb4e8580ce07c2242c04709093a0e0ae815b00511d863b0800a9d03095403082250a9607ca73fc15b05ed1d8e3b1800a8f470d6416f438b86ce0ff41c5478389ae122a3b6c8390f451cce3b687828e571cac2788732905316642e247c586ce0e2a358c36306ea1ac43e28819105139f603081ee902f160c0d582a703991da63b488169cf720e43ca4e738356089c7394e79835601242c281d09cef0a1473ac1ab1ce701040e54e718356160c02081d09cdf164c2e24e6d8c2a39ae2eb85d90a0d39a60d5804103a5399e34886c29ccb20ec3ce4e63820609c2730c367009216141c34e5f8e8a1d723cdc8390f3539760d580490b0a073a405c041015d1d962b58031037d187e3b2880b0a7d186e30d85430c3d1e1e42587869c37164c71740ed8aee170a075c0eb002e03b26aec4390b56386a683ce5d1a0e0a5c6ae4e5d852a0a646944e5b813e141a72cc59d0baa19623e8c8250fa1395e4dd89c50b56271a2e6c67f0b9717342a085ca9a7b06940d181a71a79395612b8e538bc2194a728cca3194212fa2f1c5e304491a4e25f85070d26157c38286e29c9f0bec726c70b0e12157a725ce3302f239260ab8028879b0e541cb81f2878f0f3425383c6890b0d9c24285810715391e3a1875c9c8b177c2ee85069c871ff4720c8410fcd38fe1e783e28ed71dac3f04e3d8a5e0e4c1e98449083538ee3808e3984360be271bc7070e9538d638087308fc70f4c20046578a9a154c34b86530e9d195632b854b0ca90bd63e1883b0fc50bce17a850505e518be2c485d30c5d38ce09d815502f138c613181f29c5f15d42e14e2d8bfa18342af4e2b8bfe183c2af4e2982b205ca26cc4d50dd1124e233849309b211e2713c0950132141a10ac1a7048a0852712c10b0505) (ReplayFast.packedGroup 6 0x1a9c5355035895605ca77ac6d71dea213a819c7e714362fdc818c6d51e7540be3a4874b0db23ddc76b902d8d761caa424c6070fc51fc631f874a8c4b21243fd412f8a46181c200412b825e004409541538d4a1ba20a8c11d0d563ce2005c4e702a2002c31287368017139c0a9873700161fc2815c6290e7940a604d80288ecb026c3b250278ae61caa812c0e30841408e04d85e29d871bcc76147f18c461fc2810c5e104ae089280fc27b0abd407604b8224a0370dac283501980d60f1a80bc3370c7e38da1d1c3a30dd5405631e8418a02712f40bc4ed982b23b62808c6d10dd116fe2dc85bf0abd403e38382f6a01b088c17c500b84de075415a41bf837e1f263e48792a013373c2398d1e8c8f191c321855ea00f15f41c35005823a34ba801c30d1a5940063728fff8f9620d27fec54d0d853fee34786c29ff3024c0574ff78e0e1d3a7fac39308313fce2d686ee9fe313941f24f778c063dda7f7c60708b21a221c2c04307090e26021858107113fb61c7883081bb05e406bc0d701ba00a2139c06104e53fae2d88f629fd3034c08047e388961f8a7f3c27f0d313f9636b8e809fc716143e24fe18fbe20027efc457078a0de405180289fbb0db423b4fdb8baa18627ecc35302e53ce679c84789faf04d40a54fd580860e1a7e9c52b026a1b5c3e588530e6d3f462048f150e6d3f3e25e81729f9b0f94272871083cb079437085a29f971b7c1a9874e9f9301ac1e44fbf8de61b447df4fc7869a3f0a7e2c019024d3f0e38387488f131f7c3c44fc19ed2141a55dc4cf02362aea7dfc6270e6d3ef61bc83c49f7700fc0574fb99c5a0f542004fb789ca1cda03fc07f06fa0f127dac4d51ed53e6e36886f309421f2c4278843106a3e6a7d9c6f31f631b4439b4faf9d8e3c7426c4fad803e049a13bc54d0d8104f609e82768ed71dac4234fab8da214b27d4c62d0e79105e722841707b93e9e1c9841a9f4b0e3c2054fa38af6185a7d0c3d50a0d3e7e04085c102020f1c0218f9d812602da402c14310093e6e39b86e50e2218842d285e90d053e660ba84bd0a0a1d3a7cbcf1508112aee28586ab15753de620486650ed6209a7acc13b00513c063688e818de614b2731c15902e109de13b81109c870f4c20c46cb85521b1636585450d892f1e28586a5157714d4721847893d72f1c4f58aba9c9704ec0884e318dbe1d22550c577070d212e04b80b690831a9426c483b809216140e947478df61d1a41ccf790e8d20c61e78408905f200c2458125070d20961e9841a902b18a4194873c901b00e401e84889013050c403c05d097d201609e80288fa70f8420487db0fa5121e23484868d63143c550456d8ada1ac23fcc5331c95195e34a86568fef1b5c7ac47f58a5e3c023dfc753175906ee2b881ba8ecb06bc74041a98352398a39cc1a30ec909ce0d68e3084e306a413941db835209c20d2c1a503b5085e0d382168433069c10c437186c60dc21b9c36306e50dd61b1837488f7119c23d41b9834606e20dfc1a3037d102e294840a88f3119c23c447588ce11d229ac5270a6914b6295873882d314b40b4473b8a561cea39bc52b0e6d1cfe295873e882314a4208440f8a52103a204c52908111036294840c837b068c0de41b7834606da3d3c7bf0f4d1f2e40287ca8f9b20ec3e6476390761d8a3e1c83b0f851dee41d877a8faf20943eb479f904a1e7a3ccc8250f31128641884a08fe720c441747d590821f523d2c8410f4913a642584e8820b212c0824091909602423ddc7bb10291f263dd87c887231fe41c847758ff21dd23b8c7f90ee114fe41c853e8ec320e43b0453f900e14fa3f8c80d0a7d1f36404853e89d31fdc27444a18fe612823e5c7f509411dde3f884a087231f341c847738f960e42082c777020902463b980909e0f149c783410d85421a4408682bd05053b7e26b851f1dbd1cf6295873c89b31b5426c4539834e14e273ec1ad1cf90f360d683cc9cab167472a45e3835e178a71bc5311c6d074e0d581d283a306ac0e8438986ce0e2234cc46d0d3104462378110839b06ac0e641cf8356073a0e5c1ab039507c60d681f083e706b40f941ef835a07ba0f6c1ad03d907ae0d681ea891f11a4247448988d21222246c46909190f761b583dc870b0d9c1c2438786ce0e1a20dc52f083508960d78224883b14bc20e44198a5e106220fc52f083d108629784208e9f14c43a747478a621d1a3a5c5310e950a0e0d882829c4b06c471241778a6605da0b8c53302e105ce29981728e9314c43a4474d8a621d3279ac3451e693b9636c8ee49c6714cc71941798a6605e27cac395097d3e4e1c98f9188a20f2a7c7c3cf07c13e360688f8b82b20d240bac53302e93e2678e86e89f0f00dc0414f8580d6052a7c1c45707893e062ba86c11eff15342e24f7d8a1e1bcc3688aa09ef704d415b4f798d721acc76b4f778bf23c620abc53302ad3dd62398cb49d871ab476147d9900a1f62761c4670a3a0c3438a811d1d853dce26a86a51e523dc679286ea9edf031406580289e53135428e8f28954313345504f6d8daa1ba27b5c6d10de6147418686a715433cf438a483f905a1b923f3c6d10de6131c35286e9105a21043f3883f15413ae675c835c9ed31bfc37e855e9ecf13cc28287308f9f20c43e747858f7e1e127a4c17f1e913d4637d83551ea13d96376882b1093)) (q (ReplayFast.packedGroup 6 0x34760c5892a849b0f4444b87630d560e9c0058335066e093408d818714d22a7a126c3370ec6225c35583a700160b5c8248999066e26b4374882b1d9e1ea43c38333066a0c6439e852d09ce263c4ca813702d2093415b4c1b8aa61b1a5e5c08120e529a63689054912f0f4400588971346061c19a8a94912f0b5c3b1889714d20f440058b031346061c0ce8135152a25745e587bf169d2f2e380815906c20bdc0ba875704de02ec06880d316922b6459d87ab8c520ca421987ab05652c963ab8eca94d31b347898c1a912f0f4444b8763074e002c16b850f0d4e2c0c45e88bb1346061c0ce84d9152a257441a8159122205cc0ba80d3018a023425584bb027e2cec0148535085a01ec2118427164a3ef4597489780162d323b1c76300162d2a3b1c3d10016410484b8763112e2d7a488c155027605ca44bc70113520b5c58488c505b206744b187bf030e2a6c0ac83351d9205d42a6855316c203440698adf1682224e32c83290c5a34c23b1d09720820b6438686ad17951abe36b82b28d430a2c15943d180162d4c00583d1168d195e2fa815087a30e9c00582d70d560f4408d86a10cae2c1454b86d50f7e2d5c3578e41105a4182357c47909be3eba32bc2d70016195c58246a180160b5c58283d102361aac005904105b2195c45f8159066a1c0476482f70d22347232bc6d507a2046c005903916a916460aa8e4a87a3002c4d241c382763bf20a8c6e91e5e1c62005c2d702a2070c00583d1208e0e9c0bd90a714c90f463df81c302a20e9c00582d702f6299451290370a2e047482941c38302002a0a8c00b0302002c048c17b14e1002e00581510122064c5d24091812241040a8909700160cd416c819312360d840e1830d061231e45e787530eae05643808ec91c7631ec639854d0aa62fac31486512109070e6368d27031e26241e88c7b0ea61b140e18c7887a30ca48498bea820b063c4c4409185ae05440058193183d002e0a889c7066a07d416c904105ae28a4538800b06c101560cb8946801729a426185270a2e119c44a88991126225c84b86570ea61d5c53f8a770dae24443fd87fd0f523b3c72084790d421abc77e81590e0204c409f813b02ea0bdc17c87ef017609bc109809b05660ad401483290b2201540158a01034a002c0718797020a297c3b183d10121244629a8f07032e10cc21d8a47128e297c7828a528caf29a484b908e83871ab46964151a0820b6416b83a702a20d7c48890ab14ca22244e0853303861d5477f81590e0e3b8c0ba8ec905ee0be412e81970cae034c4a041c385ae0b64820835f2156400c445888914ca288c1d38a6d21463bf40ac87010eae04fc09d81751d920bdc17c8a670a9a154c348809b0052417c4fd8eb5044a0ca431481c31c2a0a646b2505f81a242a2801ca651446400c3a9875720be05640ba90a914ce034c0688a590caa41e44fd50038d8a29ac81b9002a1570e9c3558517023a3ce4824875317971b1468e4911822a244435585171e721b540c990470ea61b148018c209223064c5d08efd02b204fc09d81751226244408a90a5018a00a468a8309014e2f2a0a8c361066e0d8419a82d706c205448558193174142ae16b8361215605461d3833720920cd44e189c10a22054285dc5b3217301bc3b88812a16f116c7cf50b58e0e3bfc3a450ab823a1aac0c99047215542ce0aa8506a16300dc05850af884e42b61e7840c92fb063c0c9897ca1570e9c28b8f38a153065c4a050a78d56145c08e8f38a14b063c4c2c1931309428e5358f6b14d9428639580111d4d427e304872ea13b086c179509b8e020bda84cc15b0505425e84b8b4b023626a284bc115023a29a284ac69705053d6609f8f58a1270564848c0d102e9423e3628a7d0d5a400a0b1c4e702c5423619a83609d8f0b5c4cc832b1d8e0adc39e84e703aa18843148169132a02ec199826ca117388c0a4820f19e9422609a81331515421e36a86d1161942161948d30a1070cf40688176a10312a42558eec9fff3ffc37647a78f4e0a6a7e7c4f309e20d047e7907f86821d2278dc5291e353dce36a8f729ee3131c7b88478a0fb1824395507b81c605d283cc3290c5634c283bc3cf1ef141d62fa8716a0e7170422d83c6984b1b543688c24a0e31a9c3528c06845708a41158db4a0df0114834c58303a53d5e2d58f56874f133483443a388ce0e8c3f287ed1c821fbc399882d02960e9c375506d8c1208ea835c0470f89400606a810089271b5c514447b8e7a3c7437643a388ce124c23d900102961df439987ef106e0e8a800c3a5075a4002768c73d1da214d2834c4c709aa2992833c5970b2a12fa832c50b08f1418e53484cf18d9416e537905b17453c967928478a0c31ba426c84c714c9409e2ba90269def08a46d04df39be6418477b8deea0c30a2c1478d609be735bc6f98e12a0bf133453690490d56415280cd019029518963128534a0b315fc82c505d944a2e0c0c1897ca0b7060c4c350598472074a82bc0d302e141562858f38a0a71b5479c50518d4e413e3798f890a59306e36886d518354136374904b9d7614d2824c6d10daa28b2823c6d10daa308a822c6911c49410e17b85e305e5410616c812aa07f0c2c2fa8e0ca07b08dc7694df3850e37ca81dc3331c712156110855e8f631ec442a5039898e1a9428a8f388f4f1e9c41b50378d56) (ReplayFast.packedGroup 6 0x1bd21e8c33507a120e666781491a25204637d8f771071203e0ef82668e53063c57846f59ede1b3a32bc48d09121a6c2908657181d1b4e7e7907f1e261224245870307061b0a367c91102ee05d409f8e488bd73c643a640c7818e0334014452780f601dc014449f808241621e8cb7d02f62bc2005c00b05b2127c44b8c0d180e0b5c5f983d1181e1b5479d8af0893f225c16c800b0f56225c1e8800b05b233d42f5850b093e225c00582d905ae064c29387ff0fe621045724527912e06740c38193099e002c16c85351e0e108c21d84330a4e2bb45748e3d1512034c4aa452796f625e4600852717f917ae00582d90bd5127e00582d9093e17ae3948896893f225c26782d907a21b1400582d703ea142c24f87fd0ffe390476287f31a2e1a9442086e908ea11e437788eb11da2fd436786d30da204645fb87550bd60dbc1d48bf11c3a11640ce89768bd7159c2d9880f102214fc3e186f506e217ac3884d17912e0f4400582d919eb064c57b449f912e0f4400582d90326127c57b4a118102040224fc8970326002c16c849f15e5149e0408fe8893f1a9444b84cf0a16064c16c800b05ae127c23a8e41105a1364572449f8d4a0b641e886c52082284481c8d3b093e149a508c6a5112e133c285853505b20f44362800b03ea04640a281490a4e422c67a85670752080c1048d911ade16340de85b30f761e4a293c6a5112e0674267850b0a6a064c233852700160b643aa836d08462be44aa8bcb1f360e84574489785b20f44362800b05ae285c5098a11140e28641d3850b0daa1a943748835011a14d444b89b519fa28546f587552066265a67ecf07087611142198a0b141a33f449a489785b21b360c0899687a3002c16c83d11426265c36682d900160f4450b8a13112e28544cb82d7074e42341af8197126a1f8438089111422142c43b8875095612ec09f8d170a6a3c1c21d8a0b141a02047ef4d17827e12ec2558a070daa21d43ff87f31e121bb450585a502b23b2404081750a8a15341e583c901a2115c3e2804903e6084267ecf05141d2c360cb8934912f1d5c16c800b07a2265c509908d0d9b06044da46318faa38fa1e8c00b05b20f44578800b05b20f4460683a7180e145c08b88970eae05ec5be8631109a3b3c7208fdd19f918c644b875700160b641e88c0705ae2fcc09a8c0d0daa119c1d3863119fa1b347a88c110a561fbc586838d067a2f2c0688bff02ea0e3c2818c050c82108267ec1170a2e1f9423c8477031e1a6c4bd8bcb17fe0dbc60185230c0e3d3c22c8a698a021002366c2d907a2002c5ea8c07022e0b5c5f990410f7e304419483351a2d18c63ab8c07022e145c09a88f511e60db423b87e50fda1ea4399814b031e01ac4bd8a6901a2034c5ea8c0519fa304437d834120fe1d2c36686dd0db218c42c0855e99fb18b4194873f05663386378826f178f0cd40ac82f694d304041fa845b0709225e00582d907a2301c08b851705ae2fcc60683a714d2225c1b684770fca3b3c0bd8b7d031e25ec6708341067a2f1c5ea4ce191ea23cc3668bc721262f52644c15902e91b363a986fb0d9a41fc3a585d50afa3c625e3cc0b0daa2054608489780160b641e888971806301c08b8517181a0b5c5f986d5074e063c0bd897b16fa33845e38bff06de11dc720882d0dd92f1e0408bc7067a420c06884bd1916040478982050b72114413682670bc2193a5e3c08105b2002c60582d717e641045ea8efd095612ec25e83c508a230143158bc71e2632225e3c35f178d338616c800b181630342d285ab17fe020477e8c8b895612ec1e44c8998222f5432a9084978f34e41b08341067a1952534c2d907a2002c60381170a2e0b5c5f98c0d0daa0e9c34d8f38912f0b641e8800b1816301c08b851705ae2fcc60686d52082225c34d8f71031e16942d5897b17fe020422b83c6912f148c44b835f0ea6304471a871d14d20ca41958bd516fa05640ba80d1161b063c4bd4a69822e05ec6458c8916fa056474f48978a463bba1e8c2d900160f443d5c19315e91ca60c98aee87a3002c16c82d707a20932366c6fb0ea63f3c39443d1826a002c16c819307a21b340c3819d0f551f2e1cd80cf08351eae36a800b05b22a244aa87638e02056419a817505ee0d8405d80d101a609bc3ab8acf15da1eac57946cd83262be21e8c3d10c871d4c1b043d186820a060c38a88849b064c572400b85ae002c1e88763074e225c12682810c861d8c1d3889707a20a04126800b0d56046c0ce818714d20b5c3668b0b15162c344ab8bc702b205d485a875501a62c1c2198b008d9b142c23c8e41105a1362321c6ab0a16046c23c8e41105a29a426c90550d9a3c4c5864281849a0d8416c8d270d8a09341e888970a161d8c3558467074e002c16b886510c2266436a86e9105620b441a8ecf1c82023423a8535050224ac0c580f701ea10d44c78ce119fa268448880d901be00dc014428186da26ac16b89990a4e0a044d38755179626b44ce8f210742263c3e581311df90a06211886110ca196c21d843308821d644cf89a1133a0f4c71e83930102033c0648419078e190c05485bf00520a047724d27849a0f4444b850b0ec61aac1d3800b05ae266436a86e9105620d43c387a91d9e023429a87bf135a0d843ab89a7087610cc2228441133e2684495899d07a63b844c781371d8d))) (q (q (ReplayFast.packedGroup 6 0x2a0c869c1871321434614e82faa19f167473e50cd8a5e14cc04d806101dd09166e28d9f048a379a865ca851326061c5625091813609541124c5584ba0892625c33d21211cee316873a88170e3c216840a988f18ac219840c95d300dc07c8ae89597312c623842d18a927be565819313dd310e21d8c42a19310a42178c44988710cc2208c429897109c21b8c4aa18f175430a46398c720e6420c50c58a3e0f4c225860521870dfc2004fc18a463f02860c4cb085a14d285fc4cb217b143c29a50ab945e3b7c51850a980c21eaa853c141067205da851c4330c4e425c39b8497093614d47f08408a12f214442987df011a102424a8534a12700f42bb83bf070d423e2ed857f046a1862845c233008202da842c193136d41e654f8193139522960c989c4812322945d2809116a522964528a9b20e7064c4e34bf18da22fc2830c5ad20bf075c6bd485b90b623740ce886ca0b3208c40050558a42148c3e25053873e170a825c57d0b021caa553cb290b5a2a9a666caaf0b562a9a46fc8df03fa07e466648df91be3312820cdb3206b352c1148d98a03b178480e49e995722f140c989e8a067059c811cb751366064c54350038afe1caa7f4c00d003204a27efc4cd087641327eec1f91a853ef63368e889f2f35146e0822f1b593dde2bf81ce9ee306b40f8801d1c553bb64b88aad031e276a70ec25703d933f62c181cc9783002c1704b7b80f60b82586c013015d282e4be8a2493cb412c37648df83f634fa452c18110df061c4d446e391be21bc0c988a489272f0455a819313c911162bf81cc84e71674139443d8b2a1b8a1e8c7352092124a126c24d087a1114528424d928a10ec49e40d98786083c1e2407b80160b6416b83d11c3a093450b8a07136a133436a8eed06be244406c87570eaa286450d850f0de6282c211807b0d363a9c3748bf5105a188476287110bd2056417b86830b7a3fea505c24d05b23bb406c875514361d5c50c86f307a2143c1af8e1d136a0b5c5038a170daa133443b887500162c3431243e9832e265a03dc87710ea108c1f48a0d1dbe282c221842d126a283c37a80d300f604021f4c42310ee21d42138437087a283c50589350726135c03f86f481b33bb41af82d9049a38744da82d710ee21d40058a1501b21d64290891102b21c0417b82f91dfa05d4753809b095604fc2458803008e00a206cceed06be387416c824d136a244416b8a07142e1b541e884cd10ee21d400587531432143c1f48cfd09e213cc28f87fb0ffe05d40b98a0d0fb61fcc05d84ab097612f409f843b1e161d3c5058621215a283c06c841500fe00a21f4c50f099a33f43fe87ff0faa1fcc3748f0b0d36282c26b8edf100628341b6843b0bda0fa2586c32913e6265c5bd8b0c99fb33f429a4eed85b2093470e908d136909361e8819d1dda09327b7c50d0a693d461a086f49e27143421d85349e13143421b85349ddb064c1e840df81be03640144ec780862ba604980b090271a6c76f458b812e02c2126c2d9049a25521c8c3650b160e4440985b2915b06b40d58210912f3b7c5754763808a123a369c4f3206a1232126c3d11c3a0b6412681931511093612683d100160b6416b834112222ba425584bb097a04fc78986d30ec6386c456807b112e2b3c10881f30f5615047fd848b008e200a567c045009212223b1c4ab097612f4369813f049a0d041e882d909e213cc7e7874f02ea1d5406880d3159e3b1c3b186f49d8f153c2aa8652959f0b5c3d58ace8da709341a0800b0da613c42798fcf0e9e05d43aa859301a2034c32985430aae15542e186f501f601fa369c24d06823c4c48883d100160b6470d88ad0da615d41c188028da7002c16c803f06823c4c24584890da61b0c1be87550a9a170a70dc5490026156c09386c309152ba6126834107a2002c16c8ae91c361d8c4564e1b808600fc70d4e4b8a86194a70dc34102e61414279848f091212a426b8eed0e9e1d5470d4ae985ae09341a0908302e614140bb80cb0f560f4416c8763159e22b637a819311591eae0f986dd0b3a1d3a3b1c193115509361e882d905ae09341e882d90f5604d41e884cf05b21b540c9876315f12b3e03d804104211d8e5678853011a0b6445688ab1c3a2a241e8800b066a3bf40ac87630dea12ac25d817515ee034c2878aed0a6a108c216807f15d12b3e16c88ad1156387454483d100160cd43b18b7b15ee2b3c37983290a5939261bb8bca90231cbc408872c9c3b0f4416c81870d9938562db863b0d0d364627084089adf13942044d6582ee140c25d84209a77408c17b4d398d2234c62bd86c299eb200c67a848a9a4f3a9c68bc48b1006042c67ac047024d300627884f305f12ff610d823a97ef116c2e083ca97eb1bcc5f8c6e91e3a1cda5bdc8970de9118623185a108c125e6719897702f21fe4281839b083525de25d813f083623b61ed80288b43135c2d048eb8bb20f72394c4d70795195e2a585c287a30b6450983d10e5225ec32b80a91805195e16c800b07a2284c394897b15e205ec5be82d717e6303426a8656912f0cf40689083112e05d232bcaf10a361b5401f80a700862f0c47584890a42303c187865691d712ac77e4897895613cc420c03f008612221e8c2d914261ca44bd83d110811cfe316838f079e3e5c39f484185b2284c47a88f315e205ec5be86f59222) (ReplayFast.packedGroup 6 0x20ac3d482b4862f32746478229192d096e04b8333207902ce05990d3049d02ce127804b0166092c2d98cbb06be0c5c27c84f70f6e096c878826d07092d9600b80ae905f2dbc259c9ed02f62b12059c0b300960c5e2998317096626c43c7c19316dd12ce0c0817b13d90c5e29990ca840f061c4c940b3849e0b4c3db81f50096081c18b87bb0b3207c43c7800d002e02ca18bc1f5006e0c5a103c7b703ea093c02584b3094a20bc01b80ff00b6081c0f885410a96167404483c307fa186430e87570d0d20be0fa87bb0b3207c403081010cf63a223dbcc9d191e08bc657478f8b3215cc74483fd0f1d0e2e021857d07151da63b4897f030628da3b4c187031624e231ac63b0c6a157a29cc92d032e263a275c181030e3472127c24f0a710e1617c8325812e40f2129c1b1035e0bea127c53104a60d642998cbb0eba1d6c27b84eb049e1cc43038603094a012c192867d1f3e20bc1c28679193e32746538cab19460c0c1d48a8f030a2672127c53106b232ec3ad804b0e42093c64c431780b6020a129c31706b2094c25ac27505c5094e27c84f70a6214cc17b82fb0582094a18bc359009612cc25a8531062e004c00a8037008200fc12589cd19761d743ad824f0bf219bc33c87210c06168c80f82ac849f093c64e45d181fe02ba18bc31719760d64298875d0eb62d940258c9d191e093c11486071096325a18bc04b139a0d64142853119761d743ad870d1e862d9464e83170f6e1da42e84b65853a0a941538f768ba3196c2d98c8f16ca19e46598caf0ba23a1a7bbc04b09ee13ac39882ad0c06073a7a4c013016d3a460208f76849f13dc2758caf0e6208bc1274e598af2394602081ce996f06440cc89c2993f012c64cc5331e922a140c68ac499270b04643c59903d908362bc820c84a7094c1ab420d841a1ce601d81ce840f081c39c4c8380de31fe3b8879097b3152c30c4bd7830a2a12028c4f909ee38e2025c05109f213dc81d804a975f16645b44b85832627225c0c59d03e12dde5d38b7382f629ca5b4c6791d112d9633982648097014410d90e1009607d417141e98a9e07a401447bb991e31fc0fe8caa8f2716640f8478f896612942cc867b078a172239cc5990bef016c0f8456b830e269a124c1931479014612480510096089c14284f70a6213ac65d875d0eb6196c3048731195e0a9c154878f191e321c659856b0e7217443c987690bed0926124804b09f213dc659878f053a1eec65d425f8b3a07b2124c04b09f213dc1248c8316ca324c65d835f05ee0be414e809b191e097c0fb8c7e849f0a9c647424999760d7c64f824f16d1014664e82490e1a014465d4b71853a0bda5b6c06103d51eee1af82f68493012c12487bb16ca320c6498b6d16e231fc0fb8c8f054e32ec65b86790e1e32ba5b8c24904b6320a5b6cc93195607ec12d8c7e96cb07d4641806105a607aa3ddc70d0a622d92125cc9318fe07dc64742498f7613e427b82f90f762db412590e71926092464f4b6d8f76327c5b4c53320652d9e4ca8187150d1eee38685310f762d963ad8cba8f770d7c65d431d8b320c723dac05b03d51e3e3c7823b21ca439c2d9478f8a5e14c48788e590b67323c65581f9192516261cf845c864b14cc192424b9966092c64f45398a72161c58b81871335161e0c0817b146d14e62998a8d0a6f2e340c989b8864b06241928485833206544b64325831214cc190ca97034225320c4c18902fe06344af431d83de00742af431383022da2125c23d049e092c64190cd19250c460cb8b8c84cb14c43ae425b8a5e14cc049825a84bf14bc299805701dd096e07c90de835316242d940eb81e202c2028c5310eb1012e18e90e921b2089c142852f0a66327464f80510476325c242878d0f2639ec3cd87bb035203ac65985391906024c07780610096324c12190ee81d714bc298853321e2175432a8e590cb232ac32d86711926161c2b485b3194e14dc1d78c8318fe03e407541a9835232cc1308265192614dc64141a9847a174c29c82171906001412f90ef1925014618e8c9f21d2089c1428237195e15ac0dc878d1cf606a411e825904a6096c6418c931966014487741a9850a32bc2b581b90f1a1db464f85310a660c441ac8357055e06a2188c285195e15ac0dc878f0f6a327418883130e1e32dc0b082a9190d06a61738c99035209c4643868b055232da18ed0e9044e0a1427c84f70a6214cc18c82f905ee086c13a8c9d046e32bc2b581b90f1e1ed4190831d175e2f645b8832505b22f5a18ecc9d050a14c45b2832b063a39445f74b658a6214cc5bb8b65063e0b645b943218a6214cc1908329064e0c6c5b64321850a14c4299832116ce2e1419182d917010c86298832d0642308c728c18106212db68718b6c890b068c25984b5096e12940dd81b71d2239440188cb707fa121464350f38a861712878c5930a5e14c42ea866d0c9d43be2c781a4a1db31040c08b1ea18f196c86350d385b2434a300c6010abd43ae2f4823aa1d3436464750e78a5e14c42f0859d0cb1439629785310bc2164c32c50e385b22e42870c4f909ee09d417d50df80ae039a86cc1c121a7437c86c90d31559437e29990df150525a68708b6b135e06744b450e1a1c2061c0c5892ea1c3276c0c18970a1b305ec86c50df8a6643765b58193135d436e4c890d98302276a86bcaad21ab)) (q (ReplayFast.packedGroup 6 0x46d635591b4a36f09f408851b59ea6390441686e6a33f11048cf4c29886630a28d9c1811165448628691209e4b133428586ab1e4943f621d90fca3633f8429a51af8b4a19928d6c5ad1ec53b2e37d87511d9546ae08b8478a353004c0128126a34f389c05b4fb98a46115c0408edf06ee1acc1e385b91f7216fa8d2c48b091e135c7304f3d86da3e3a3a4cf3d0e91468e16a821104e61a0a8d0c381091d309e220843b184d467e2168c34a33b15f43e2519b81563f528ccc67d0201465e0558b309ecb1b447b25195808a072a8c9ce2d0e61464610d8266a0b34164334518f8b821d728c6c6b31fcd462e0d881af05e5412e82587c49e671af47994f4f8ea21bec7a74f258b5a3c9437350c58a5e0f4c86286391c9a141c8c4c7cb1d0509ae135918780c207c28bcc58722f13d1e09b83271e8d45e68bc8185133546162be857b1005460e3538f6ca30300fc0945179830e05ec8bc517f89aa1b547ff517d83822ff28bdc5a105523b7a8bcc185162d20962268824a2ef1b7c1a38ed71fed45d60c08b0ea2e7152c30b51718daa413275ecf011d7a3caa706c30b0bde38328b6c5570c2d1fa6185916c80c714543f4405f80c6017a8b7c847011a3c1a7f5c4d11fd51afe35f837f86fe123a0a9c4c702a545b62f787129fdb10947f643518c8a0d42795c5151e5545ae25685069d270ddc26b8e9300f20f120c2c185031a05fc4d2515ba2b6210a8b4ce830a0d179e2af85fb07aa088c2f351678a1e4136266904c8a77122429d848aa2c717b45a850718436300272dce5b0a0d3e568b19071181d1b863708f94a2cb1b7c1a38ff6a2c70a1483886ab18dd458635d86b50abd457e0ee8210a2bb08ec2f483e4a2b71fcc8acc5ad0dcd396e3838e5b05f2455e2f283dca2ab16ac3b9515383820b8a8a8c0e704cd3a4e1b48e9287cf1c4427283e69f9b1f547628fcc86a31b7c1a8874e8fd3046c3f4514f8ae6170a2d1c6dd0e9d0e761ce85a28f1310a405f81690f1243927c8c4d71f211d9e37387670cc93ff62a08ffca29b151c2ac86c2a25f151c2a785c4924f150489743658a9e0da42aa836b124d014e0298364a29715242a885c49e73131c79c40578126015a8a4cc23064e2fba072cf1d1ed9015e02b80e49fc701247f1514783ae13da751c5431d454516152804503a1450e2f8866aa283011488e513f8b5a0cb46df513d8dc21b6c715513b8b5a36fa89cc1eb03da01942cf51378eb20d8289ac3971d152a861dd8aa0a267042c17b4f2b898e3caa898c57d0bb218523e3c0350ae20dcc3e3879103460c2c0de512f8a961852896c70f1c4144ae2a185530d85448e8918d309c63015c0414d9b8da21bcc6cd4e1f8de6387a19dc33b1c6144a611c861aa24f150c2a986c0a223010c3e242cda2464442165c2cd059612fa70fce1f1e0112962528506a24b15ec2be848ea24715142a98614a2430f3c213862d212e1cf288fc4271edd44762bf81d2a02f1d5480b511b819e04026cdcd9b0dd1446610f82f8a22f17d41858712a22b060c4ba51138b060742828c6d120a144462bd86c0a21f14bc1c98e8aa21b1d541b0510b843609a2070c0e100514426281841aa20f0cdc71b4f179de63c5a80cc36d08e64062882c62117e93e2634d8f88a2071d5475651018316061c49b50ff8bea0f9287ec427186943ee3798624a1f315f483550f78726032287ac5830d8543c617982bb04d1396e29887071cb60be2874cffb0d8609fc17b4c1b8a86306a873c6ab08f1121e39884d7090d439631590ac9fe3137c7f84f2f8d4e17b43894d9b9e5e1c42666cd4d0456366a553caa70b623332871c0a1014e00a244fc8bf031a227a190c18906414386034839b08b9437e2a1854b0b9143666d78d47045e372a869cdaf1b7211cc68a46ef872e01a203ac057006e021a039c8b1115e00a2000c073000201d2373c6e7092e1bba866c6d12197189c78ac73d1e2a42b2864c3490fc13e9e2288fa68fdf1b7c36c8282869f05041a7817689c714ac76787ef09c63eaa85ac50302e1274e2d685ab13a5422e0cd819f12bd0c760d6831c97eb1b445fa4ff389aa3fca2c3c17f0b0d07a60d681e89597310c565506f88664322831c5751cdd205636b8814a07b04ec0b85033869a42d280fc3a720c51dce26a8f6286cb0d943b947198a161c627dec5931f7938762ce8e1c9fb3025c8454ed982823f620ddc3451db1068e0d181baa02b1a542a9854d0ca61a5c3a74f278a563c9a7cfc2ab20dd3dde3808f1091db09ec772441f883e10741cd88ec9e873c1c2208801104619aa79ec6dd0db23bac76b874a9d1711a47454417885a0e3c204409d8a0e027420b4e878da23cf475b47d3879e1f4a48ac1590a661c04291850691ef108422e48f1922a23c435288f6922b1aac35389148fd31ab43f484789c3f213476287109a3b17bc70f49278ca21082474c5050e5d239e47489270c5a239a474c62b0c4e23a2659c50d1fbd325e64b818703022192175c2eb0a0d32be12d836092131c04397412f889604ba482c909084e10dc4824909921210b4481412f86ce0dac09747d78fae2002651c45306d60da480a4c9f91be33746a581f71af5326643f81931169325e447817b118131561998360819303241ed841a8e33130c29a47138e26137c38c45b38136178462a44f789aa1b5409a8f63070b) (ReplayFast.packedGroup 6 0xcd46448ab909620be405d80d3018a1b5c8458ac10d16245455f5239a44e2b12919c6271d09355e21986271aad489691989ef158a2b1c4c98b25244948ce9198ac8a2430ca48905233a46648de7608ab8a46b05c42818ee0a4671b545628acd157e3e3455a832922422b040698c8913260cd49124fb190a21f7c7f64809901220340414d6f871e10bc3138d6f1f6148c608a8517136145ce08e9172a45f19546f451738a2e45ca7abc3231ead2f46281840093df27bc5e8522d81c63e2a915c6a702a13b9e01f8ee702513c9e08b8f268e7f1b5c194873e959f2b3c83450b388de42ca424c523109148a609a87f68f1f14cc19a81590a0e0be404f8224840f081c3c742419aea33e41208d9284bf098412f5227833e264a912c19f13d5488e7f780b6840f0604103522182ee05d425e850520fd07b60f68b6d03d6153c00686ce889f113c7fa50e78236439a90fc44519fa1caa90ec1931599204629086fb10213aae2b9866d0c2d1d860218eaa834f15dc7ea408f834e023c0268760a437147c3b1521980b2020a90bc03d200d48562a9861ca427182448447c98c421cf20d1c7c903451d8e0248762a13f1d5c84f4fcb831e284a76cced90a0a3f2a87fcf59097d10c61c78431081d41d61e790fe9aaf355c38c440b899a10b483a840b0fb61f7c3fd88510a6a137c7d55075899a1b4427284dd0c493d567798f54a09f1a94368904e9f6f326c3878cb4983b14741879074882f430431687fb0fb63b3c7db8416960f148c3098908944f289c60e8b06a423210437a4d5f9e1a0d3438384bd1abe05d260ec193183946ae28b91aaa41f005c058520d8a42141a905c32322410f762ef83dc9d2702a422b85a1021247740518e931e6d12e625c83c49d8f0fd476345d382b21c1c1a682f8834b163c2e9824303494826368873c88f70c8c31686d108f5168e0f6825f0b45481e2b98614a33f147c1bb840088430d54071874f0a02141421084bb02f145ce36889b0a25b14543528ebe8d2f467c71286970a0d096606b8259122126c63558f388f1f26c43c78a84a24f02540584dc3836206bc17e4dc19b7e370c32e8dc0a23315048b950f3a24e3e8a115cd430456364a4bac18f12e9388e8968e22837f00d40df8370a1972dd40bd89fca0f700a47419118a05b180c8164fa18a46184c71a4793840a1e4a742c7db1d9e20c424d87369c8714741878e42930b0cf41b0495d8b2643cc3284941928226144ae4ded82b237b26f7cfa10abd37b61a48e3a9abf02743a741ef80ce07ba6abd1310ff53556302855e9a470ccc1124d21a24a123c24583fd09ae3f52684c2550b3239f2681c5cb0aea043415086910b8a419c26b86c68c33089c30c476989560b1c3b4496b8b321da674281f100ca12fa242c33321390c861df8dee8623398c1ab4291812a05c2147c6a522cd062614781890ed10a3e1478485062225aa147c3211519021e00b800f010d0a261448ded051e0a541438d228513340c1448d5f05223552144c289052e355a681cd031a0a0a2c684428f9bda34841478d2c9bdb0a64149828d1bd9085e3468695055906960d28005042d37be2bb85c89ac30cf483d4d598682190a697c15502e11a2e21490ca832b1a2c4a18195146d1a2e0cb8199127115b6345856c9a4b07dc6c04d0b9a5e349468582891ab1349614982871a4934be6b08d2f051a37ba902cced075a3802901c395079148062ba86c287b30f6421040198032007c07450cd885243328ffc9271d1147f6285850d0a222cba8fdc6d1196547e62d289e5899a27928fbc6a70daa459a88dc45122351d9e2d68766a3eb1a9c8b34fc3869a05647e18e37097a16cc0bc51f3899a16ac7838ebb0dc947c642191ef8fe6054a8f6c57903a104b6237846902591f0e6ef86611bad1e5e1b887c30f2d47ae1a681590e0e14c472d5013813a404a8f4c1590e0e3b8c2d982f88f571eac854813f02f1479e26b8840a3cb034479a51318fb63b3c89851e38bb6175c17c51e1854e444a8efc6350d0147760848126a3830c8c81551bb8daa3d1a5bdcb7b05bd44c6207840d09363eda872c4bb02e1411632091c89b170ca40eb8d8a96f32b9c5fc818116f135ce1498295050e34346bf90451ae5422e2f2822497832f0416f5065885243923f8c19121150cfe19f87f0a0c7130c832503d898647027f3c6db1fcd0fb61f6913080eb03e403a4f9b8ce6418a764c1552079386e2958f9a8747134c1d14977804a386a39fc4250e7d18e609d89768c67462c764444b87a61c041298607089618cc31c87310b0246ea8edc34b1fed1b262c186c8a3b316bc7a151d78616390a8a0cf9f22821cc21bfd06906fe074a592c7011649467e237846d050545ae256841a985b19348e44c299852467c6164c29888230a23f8c7550fe1390e2f787168c671c2c319852f07a6112c8b58e42a1cf133487351d58afe070430c50f788a243da8e7c5bb239d474e2578ff6a3a30cb478051cf8b6a157a80dc46b203547362d58664a397181c22a8400a39303548e3c44d238b0f4c20e51c38c261cc2873c50b21cd47062858474a37f094c17c8ff70c8a4072798c52f1e611f8e1c084888c7314bc1e9844b0c721f8c30285fb1e0546f61e9893e81c3022c2e58c9e81b7036c070444987a611247fa51bb8a5e18e4781c55f1c9a3c0a8dcc5b5078d)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c3828ed70bd53f160068fc4a23705ec878c18102fa250a868c18114c9433e0bd81811425422e4da819316f941d60c7896ca05f17b461d5019823a045451a4fad801e3eb25c7c181171d403e0c1895ea013046c58a5005830e2a727f3c5770aea200a7e5c18113913f260cb89489eff046c4d24f7383f636ca7afc12b200911ae0d7846d08d6176c7af4f298baa15ec390861684c3167413081f29e47196c8944e9589fe13f48684c7f841647b2252c03d2339111e01f812c86e3128c25242f586e20bd422346c78a82150c32844c5898a3c8a0dbc5750d8d01c601681b718fe01c2176c39f200d0bae17682ea8db71b6c74a47f1834228dc4bf818f162d06863f88195134a068449548e582b2403a454cecf1f6521ce472887311510dce1d683728ed312f43b4412f8a4604ba441c51911053c3e1a092209dc71d5c62a4ec780f2446a1bac57106e93aae2ea8eaa9d6303ec763405781f2015a757c4c92355324e1028c929d231a3490049658e1225921b2c365003939f611c8e90813f027c8ab4d79813e422a651cca3003935be12a8e7d0a96424265bc707237d121e264901888971484243412f825e112a5fbc34321e1138e36884e286ff147c1bf498789aa3c3a4c1c523239525ee0408bf692cb1b6c8c64375806a0dd24aac0371ff124c63848fe68ba300dc04b85d09253011415281ca8e53010c1c583fd0e52401a489c263219d2436486819d031e2d52443c887130e29bc0c78b50910f221c4a28197134d221e0ce8886921b262c0c989649217217449743e987d2241e4bd890712690fa61f48fcb15e10fa61f48907833a064c4aa437986fa0de429247e38a3e1f8a482d0091bd523c66bc8d4903f23742473c5330a0e12c40b948e1849a250c537843f149d236e0d7800f0046026c36748b9831e064c4c14893832e24c2146cdab1a9a0a3468d4887930e064c4b04883885641d2418c83110bb3ac442dc18f033a2ab2418ceaf125d1f765d08ba70d4a2e9229bd1790a6e2a344c7819f152d14de65b85368b9315147bf4421866a034c644440f8ea240ba1d1c64d0841009e37d87510e95007664b801d111e23042e4801d111e230441883a31172244c08b8015004e04a444385550a9e0cd46ac89251d8223e40c7885d1f1a224c47243a3803a230444788311252221c2948921081e244c08b86a51e521fb43998191120213541b383691d823bf447c84ab02621b547b983a3029616947e48906881f0074460888f081e17260c88900881f23c441842ab8d4a2fd2147c7dd109e35ba00ec831003a243a07ec80305561222042c127091d007619a83671d823bf42558883066a32241478ec101fa008c00e80e9002a0074042854f0a8e2f0400581f10b92216c64f829d213a073a147cec111e22f0419a836101fa007400a833505b202242a3854f0b92322405d88f1081e3b040ac8c4b03e63bfc4738755051e02ac0e78c9f1146064c436428f925213344438905051e242c36887fb0ffe44c43f9862d0dda236c2d888e091cf15542a787590ca63fda207c1591896221c1b5846b122a356484691fd0eae239c20748f19dfa12ac760833506ce220e01388b922e2453207ec929066a220c34d890d1dfa12ac07e924d248d03f619a8c891dfa12ac07e8ec102b20d9c1b4854f0a8e23c416c85c508b63b8a07ec36706d20f0c07e83c891e315640138283213623c2923c8b909ae4532486d247121a064c923d24710ad220e44188b909ae493c8a65251832e215a927c4d7066a0d9c0138ec122e345c4926c367091a200c8d8c29f1e5945c68b882a9091145c67538f2ca29b0d9c00a8027024e453424648839252221c4418ec12362142c0c991711162216436a8435209946c60c988bca2e33bf4255833519123b041b383690a16064c45886d5209a108c7714883866a0d9c1b4886511063bf464484ab032e215c22b8ee381f20f12441c8650a22221c441842712523b048b8887a9173148445c4c998c5a0c8c39e490f9932492c0cc8c98881f24a4266840f120a46c2481c90f1dc5103e4438905215a103c1c78902a12f3f1c487c4bd1e1920c6434890f11ad125e213850d092e126c29a8fe110610ece03585a507653a1628683cf212e3a1439b87fb092e14d2851c50d079e1bcc851500b832621a2439c19310e524a6463891d0326226248bd00b05e520fe2908367002a009c244883f100524360ce885891f7065c4a0428f925223ec492890d122e1b54213828e92173dbc38c890aa497067c43252499e263f847f6517f826a45fa41fc6bd024d1c5638a8ec5107d491e0cb8864a037325c46b490f8326228245cc7010a66056480d48879172243c0c98886a48b3b045e052438bb64242474c4f311d130de380924297c730dc3158be2a4873cb439751f18a42200a801d1f10e211dde0cb89328c6310941c784670a260dbc318877693e30a9c80181ce892727c47c68492a47f410c11292398aa60a0a4f8d23f139a0abc11e81d7066a07b44f88d76a43b1b548f4c5ad247127c619a91e90652487419a9243065227c48f4ceff23d23222921d23f066a2734157823d03da49060eb8d76a43b48745e9523f866a462a91ec1af035a034419e8266a47310cc4f252258a463cc2345cacd244a27bc91c89eb0d1648dc91dc329156b3e3455a468b9f1a1c0476081591dfa) (ReplayFast.packedGroup 6 0x2226280850305ed1e3e27785010e591d261ef8889168e29943c78fd3164a31bc4558c710de63b0460c86d70e922f9c194852d109e3bcc91490088e930cd43a448ab8eaa425a3c7caef0f1e49121d3cc6d074e1b547ca81508f1f0f7c4448c6d07be22245778efd09620cd40ac8c6b14ca2d1c1d3903322621d642918701122a0bdc1ea88ab0f1e0a847d051319d82306419a815902ea29942e988e5120609bc12e8be700162edc2d69146a0673b0460c903318e2002c5db91ad10561ea4914818f17ce3e344a04aef87be22247e9474995de42922f5c5eb0e9142d63108fb2a0333ed4636500980162eda7e9ca6517422d1a577c459208a007491e86f501a249e2555c7ff0fe6460c8d68aef05b22aaa6aac5fb1aa93d86192866c9dc318848854b718c5a3eca445c4332261222627088891116064c7704b2f81463d8245ecb710421222e4458888917712ec0bb488b830e064c0ce8a95117a22ec7e9488993462cbc4d1888b111220bc0cb8fd3866a25047e8c0a90de93f0e4fd8a5914ce18ac53686551b153b860cf8b1498af064c4d18b2f833228d2526cfc30ba523be3df8a6c89c32cbc2708c5691573e3485244af8e0e0564299834d1f8e12bc71b44e18326293219cc3390de903f673080fc86eb3f442708fd28347068c1ba46e3808247b22add0192012266a253c0d308a649e40698caf08a642d425384bb24ba14042818252894f114c0698caf216a1fd4320863d02e2140c0938ee124ba129c0b884f302ee156c93d81010dc60c44130853b00151b8e0d781ab214e083c455875b0cde41b411586e2915706bc0d588ab20da488a455c55b035615240d886c311560a24477527b803602240805279806e040293bccaf0a4e040293ac7cb07a64072939c63d0fe943960cf886091df23bc0cc88f28feb034c229841d0fea140c87250b581a600a431c90b50f9522ae0d58d0b1155499e6b881f71399498e3808eef222713cc17d50df9a020a5c6a850bb88d221048d344c59b2e35241148db084c309842628609014e1d5c39588e920da1c0448482fb0a42002c88942618eae09840209027205a0b640e75027a23a41a43954fef9cfa0b6424f4ef782f62ab22fcc2291b2909863ab92630bf23fbc77b8260a03b003400b80b68b1b013c2c690ba939b33541148cce84c327346a98ddf03f207f46c08ce301fe016c1b082610d0d3fbe3ab92630bf2002c93a82d900f63fbc7748d0b24d20a0a77bc757098a19b2771c5270421333638082fa995f0dac93945f98d3217e262ad26d04d117e626287570bf219b66dd8ef71aa517e69318caf0c0e31542fc866d13d210643ab9027001616dc93a8f490abd10661b4836b08320072657c4c524c61d5c11589e9001614844844c55898a498c33d869918aa08ac4f4c9e9040d08ae1158caf1a9a08b46a04caf845608bc6664c558eae19ec229801d08b2409c00585b70a421cbc7a48f688d33082c72c44c59dc61d5c34c82d9098a3154342868108b6437c6574c558eae3154262901c9dc71a649318757121214845e04e1d84f239fa2dac63b0b6a1a1a657c0971dc60892375c09724cd1a663ab8cae842f1c0413d86b5042e1a62318c0971a4513163df8757211a131483c925a898b18243ab89090a420884846872b035e498c318901b0dd608cc07f84c48dd749dc8b08bc0898b1d5c304908d12121484005863124ca406c2958221164a1cac34d81af24c6132470e85a501222f0436886eb0d6a458441691cf24ee390422984c49c3b1a0470e8c9e8c631d5c1b083190c1224242908509211a1cac34d863101211f260c98187150518c61d386d10dd2413441584231d9e1f2434244c58c6229945278a430a261312318d2792112497c59e8b310c622c9a93cceaf174305ec5d052778d0a164c34452758a421bf4359872c9ae335d41148d70a4e70da492e801ca00f3eb400f800f0a4233d475084d7200d49c67748d20a4df01f41e5526d8c82007431a526b865a29d27a4c0211e9149a600f8011016d499e01b80b6a4cb2ab44ed817b16d53a6e8458e9aa4c70cc4930520d88d24832930c75706c1497e4d18a95030e2d1a4e0c82f174205ec532482f832606044e04207840e20ba83cd0790302495a865d0cb15b54976229841aa4b729d45d4817b16ad49660bd8a74a4af061c4d65255831e2632929d0851705493e06b86cea49b133429a4ea18a42123a567cacf1005043e008810f1d41491e00f8011015d160e2c18e6884ef150413b522b8daa47ca36ec3370b8a39bc36e8ff6a44315e42e246498c921b748ed49139db2244c0bb520182b20be284ac2f3212a0be28e1c5232385022e142807b011518de13d869888f3047423c43218eaa1a1434486370641472e2f6922aa37f1b44266904d09bf137c5f851b78e0e0bf28d5c2251af20574283518d94e206445a950139c4e3aa2257c4af202506560ca81930fe123961a688e4a2270a8c8895175813603a28b8c9a50876269a622cb111662067c4cf4bd98a822f625c3d175170d2c866228199164114be298852f0ca9455e28f8f3085870b0c25f50d19d0620148db501f898214ec264d01f074e130c2648a70a19f43444e040638992018a14dc6a70535422e867908aa1e343c44e15129832605ec5d14ed78d4e02424f4c49313d11c160c980548e0706b40d782688bd7)) (q (ReplayFast.packedGroup 6 0x3004028874902b22d2434b8a7514e6284c5388709203e3daa10ac191146d077636886f30686086c179827f055e08f40c88aab0d4e0cbc5a787b9107a399476787370c4208548858da303ba34c456c4ba1867a35840718d64969f147475b4b0d93620e9a581cb031d82270a581ca75144a29cc50989fd0dae14741948e81109a3b1475b86a714e12aae353819491170ca40ca47f59ebe0e9a0cac51d1d7d06460c881948f7b201488741e383c608423d6c1c104210d7635e85211eee0d743ae47a387a611343e58b2e8f430d0c10d909d1c7609fc7158ad91ecd167e368902b1e3a46b21aec6091c690c1e00e80d3195e0d92181c5ad236900860108b0c84a33f9c2e2419586b2065429b41d988b2181c34141958b3e06520ccc6f31c850656760830703320c0c0ec8aab16061b440ca89fd1d0a29bc1ae87bd1d9e1e820eccec104a104e60ec813884a306641838a750b3e2c0c51286d5069a0564181825113fa0c6c1ae87bd0f523c344818c89026216cc159826f236d0c1e7a282518332094215bc627111509461288185138509461838251056e2c0c447888d0cb61b4439a8359174227f48e08629109e1fcc7858a431dca1144736430786b21fc215bcb0304a21b441ac81990fe214dc5a78ec1111a223c7c68159155627f418387010c121e8442787f30f463ccc26486ed0b4a0adc0e0906d043e029c7ac817101f603e48d147a18da2482464c87f4860f3e34760825115562c0c53983071d723c02128cb0306b22edc0cc87f10a6e3b044818f0d144a3e341a688e50ba6188409886d513fa32241378213063602ec15982510f421eb215bc35905c504e609c82b68a37049428f91a089c3145c28d84e098ab078462a49b18a2e04744d84e85a3820c8c75c47a78f4e40424f8c4271d09159e4f881ca883f106420f43738ace0dca0d0c3590341227e263904e8ed312c43b4417f82fe227a5f3c36917cd0bf638382fc8c6f1c2431b495581f22552794c66f1e512c561d38b149ae70a146b94635899649220f6c1ad03d909660d782588bcf046c4d841df9c9a18d42f340c782b63a0c06381df04d903661bb80d89f4b18b47d88c989abf05646af4f7984f21642636c0d118da4842778c1250fc510c631684309c7b0f3c71e4be78a8e15645f348118ea22042772c75d245d39b60698e6324f218e2135c21b04d538f62128fa49c730bcc84c82f89c6719947bc881f09ca3bc2404c4691011006600c8e329c6f0d2407188bb083537be77286449b2339346f74d2f807e1232253c37d09190ec61b683b081930324253473b8c5a3ec439d44978c5a125c9054d1f88d246147364c71883600721bdc37b091931be0688349195e05dc719813f165e31b60d681af04cd31ae735861698c700740634c579a5e129a60cc0cd21c52f9e936836b204a00723fac6210fea296a5dbc19914e9167e1ac859e97430d24476d09d036223b25b8c3eb01692d3e0c8819914dd167e7c681a083df3e3429b40dd897e167c0f740a5814a02b47ac80dc969305641a48e3895570c8c18f89f491db03441a490c91c66184609f90e28c031844300440f8d6a23b2135c26b2215009e2078aab004d103e383840e87470d541d180e31691288e2c98e4b1cdd1d363a68a230e9d091e67c82471b252d361a68e3696973f1c1a68b49897a05da17ec34d02b20bf259dc4b11c4d2c0e0cc918c82ff06640bf88d495df0fac1fb850695b339c411d4aab8c7a0072533c54d14cd1916326801d0c8929b62798170832b0d640ca4a6b885a2912533c5530ca5299606991c6904b034c412409d8a4a0272334c43b0cd129662f68666886302f42184069819601a2511c6fb0ebd27ee1a68c8893b3038c71e45298a521b542d5842f1e160e3c415917f0fb636424d1c3a718ae0e9c61c819114c925060548e8291f716b44f2458b8b1608ea477c093020120be2f889ee8e931404281903a895f003490743a7874e12bc3df8b4f13462d1c47d882e895f0e9c3a4852513462d1c477882f095e2d3c47dcec116061b5c19a81590e9213840ce8c891282312c0698ad922422cea477c3a7169a268c5a38b4911de2d2c581874909c2133c5558f1291df3b04417d25f074f0e9c41788ef14ca1d2427088fb1d8227ec51148fba19e20be0c98749074e23ec1308757105e0cd4380815905f20bdc4ec80b5012e08dc85080b093b30e9c41788fb0eae06ec0958c07022a347a47dc19311f5270636b912091f70e9c417874909c231ac85287bf18e20cd40ac8c4b19123b042108be718da02ec60c8c6306524332417c82f17410e9e3a484e10a4a270457783a714ca29ac51188fb1f86299a47dc8fb066a056429984e1191205cc21084b114b2428c5368707013a240a1d3c3a7032631ba1d3c9d913821d2429283a7095e064c603901918e10e9e4ec8aef0e9213840c9851b180e3064635830d0bda0e9a4eccaef13821d2429284e116e22edc51189d91f8712bc53689fb8dae3f4c4fd912114b2065c210894093b3288c19a81590e923f4c0cb8c8902e6250406580d309620b640f591eb1f8627627e9c159189623ea5dbc19316e112be3aa84ae96e33f4c5f38a6515de306409a8c6f13820cd40ac87490a4a31b40c78c8902e6250425882d901a62edc63191eb18e21fdc3d88b709fa72704532815918964292577cec11381) (ReplayFast.packedGroup 6 0x51e0c88bf9181a1b443ab8c0b028e301c09581171a5617c460185230152058c34d8e3482c7045c28b88f311ea3abc0bd816316fa0c6437a41478a42051c71a8fc511ea23cc1138ee9165e042c01f91dd1f5a06445fc8f9f03b1051e290819117f230343688757181614ac113828f180617c469581471d42122c26b8bff034e16ac7034147998232fc290846909aa1c6c85d91a709ae11f401b8bff1bfe33ac2d583a5028e3ffa147c521044e16845ff8e3503222fe46068757181616ac29084690da2135447988f50d361c6c37287f3051e301422692751e622cbc0aa817b16f910ae1f4810780a2085427484d302561484113810708561c7439087a1a4e200fc1fe83f123ba0dc48f8479f824e4774899442b842a04ac2908fad00a2089c774803f024e4774085842b03b3089c3db822b03b21c0490641d987aa348c4444107844e0644480875d020e181c7744107825614848d48fc5044e3ba401f8459165e477408381d9107629a48a041d98a42089c3db822b1c6a11a423f86b90d661c6c90683d503b235e2274c0d7022a13a40958d1489d3035c10a87f109321242215c7012281085610a842b09d2422c3cf8360885708540c88bf8842b085406b8191085630fa274c4e9211613a40ee479f83220cd45fc46978bde17d462c44e98eb6085606b84d3042a00fc0e1812689a7035c08a8d14892305ec83a4215842a05ec04882319f6a2e9a10ac17b1751084e760853681af284c10a8a7514e21b44586821501ae014453a821304621c041138521092220ec8a08ea105ae33f2248c0d7042a084c0288a7504620b5c4ed84038366350a118c701044e29c41e889b1074e1484118883b2282160c7504231944a0f4453889b1074e12644e1832b044e08c4774840306c219b41738d0a88071484113835f1f2e1c84938423187a229c44d883a70a4211a41308a6f111a223c38082e11f72290c78587f3051e296c05484a08427085434b8ec114ea01441138a7114e6270c55584d3065a20f4423884513fa3b3c3f5879f1f663d4c31083a70426293c28f840310760b5c4948cfd091d084e2fa82d717ee276c10981b30461100e53a8a7314e2134c41e8ecf1f66188410a80d70d2e3b044e18aab065a27f40a786f30a3a14ac02891c914b63efc537845905ae3dac4ed8491036613a42018d5a8d2f035c34b8a748f0b151490a469794e229cc5128aab06520cac4fe8f8d1385192e11380b489a71a9c5a740d7928605f44e186971386035c5278943042a29d40288a730de6307441e88471d9e1f644418a5b02b23b046b08a2513fa0af61948fe481af250c0be89c3042a29d453886d101ae0af41d340d794e2035c5398523131a085206bca751426085455586a7169e211c42187eb0fe63d4c1d380d71d82289206bc3191222147c50986a7111a223c7b583290982134437389fd1dfa322452185a501ae0ddc4068c8a894311341e991891e6107662af926d20ce07620b1c7e50fda3b3c3c281630a59117622e8a790bea294222ec5ef0be22952197c6ad206e29f2031c9b51d862722028c06302f627b41978051074e29d4509917314e10af64d88a1280a30cbc031814f111e29d4509888d14e2446c2698a7304c229bc250833105ae276c2d687a713fa086c84e805101561e845fb82bd057e293c2a0864b1cde166c52d8e8b0852117470147a7865a36b2250c26114de29c4512832b094227f41998dac89430cac09b86d1102a1284427885313b61fcc3c58f0b02d2290c05d80bf1422114452d44d395561a9c195832d169e28944fe883d04363b3c85a8bf689431b5c40a87b11e8d0cbe8bc806380c62df40eecec116f5018e0ee8063065e04545e98b6f094225743fa8521174a135416b8ba517520cc49098eef0d361e9c137909d09a5257625088d711aa1d5c5d28ba305ae2dac2d684d304361e845fb85411cde36ca269cba517462dac2d68ba916ea18a46db895d1b6512866dd8ba917061c0446b88d5022a1d5c5d28ba309a60e9c290835f031e25b4250821b207638e40ad85450a9a1acc67a84d71726170c2d58d2917ab3f1487144a189aa2e8c5d486d7026a14ac5ba8329102a18a465e884f1bee1fcc3bf84a10caa45543768fd7071a2e4c2d2806b1f212f4e7608063065e0cd4380815905ee2f04290891e931b1c0419a815905ee247e77e81c30956043467a432f83220cbc5c647378e6e18a43138bdc8e6f30d43168be080c71cdc0318b7d18223b0419a8bf302b20fa46258bd5065236b248ec21b03864252031c1dd0e6e018c39fcba717523ed45d24063831e018c4f7898b123e24845db4063831e018c03fc7592119018e4c686f31f6a018c5e7891b123a26241d380ab18b61cfc627845b09ae0cd477e8ec10dea12ec03f82e08e7f3e342108ec117d6319c39f8c1e931b2f4c4918925131a2ede77e81c30c212c0e19a86f48f73086c8ba44d38da248c21bac42f09a61b5c313838f06e91cde0ee8191187e2fe4215cc411f6a30f205ec62d085602f478a41dd83ba270c34bca7514e21b440c88a3714262c3424cc3350e02056417b85211dfa3b540e184ab1a4d0cbe76082de83bb27b4581832f14ea284c53981dd14e10cbe10d821506660bcc137832f16fa2e9c5d48b83174a1b5c3538f6b169e126441e87a91d9e0ad47d981d51dc10cbe10d833305e6))) (q (q (ReplayFast.packedGroup 6 0x144444a887b10e22214435886d1529221636a834102ca16b40eb89e51af6108c21d843322962774069888490f721e443d8a94912b225444c8a95814e3d4252bc449148b0d044bcc90318e2174a449c9e9112511260c98448922710a491947378cb61cda197c471065d18e61b4863889a70da44bc442589a610922b1c0f11619097612e8b4e8353158c0d447a786a6244a3b4c6b91c051c0e1d38a948a5703e429544b7896e1da22c6c3fd0f4d15762ae8be6818f1c0c063410f803e043a0fdc1fb0b1927662998d5e929735c469f444b8d36112a385c70b201911264a5844908873e34443424d928a09342218435148a276452e494b832e0b4c4a5844893bb0da493c86f4929727747c6894a93bb14441e882d91f1a24bc4a385ad13ca1dde2198441049a24fc4ec893a8893064c224888705a6289c210833505b207b44ee459b884e2972224c1930eee1124169859b1b0a29fc2668a2d0a22295c29a87ff0fe646b416c89e294af10ec0558a568b37166c0cb8947099a0b64703459b860e0cd48c589f888930b4c2248a2d1b0a29fc36a85110842298c16c843311f6278a224c07f05a61ddc5db83d10a66144419a81590e020be46bc920d0992065c314893706523b442118433088209342cd893f089224ea703c197128e24dc4978d8b8652167a5dbc7770c5214cc210833502b21c04644865505b20be405d8b6d1af248341d38e071aae362c4eb487190e221cc5db49f9814e1bd23bbca010eee2814368851105b2273c2d689e5086610844fc4a7b899a167a4ffc1931f91277632a8a7b13fe277452e862d1b15381e5168d571441244e0a089129c070e0c75049399e2624e26ffc6d519792e863208ba0820b04145384b8b971629c2480c8c1032224026fecc1303222c125c8ca9f03222e426fdc3fb0ec107fe0eb81fe91171bcc0c98f8d13ee28741948fe5109a214c762808d183a42ac51890bf085a37ec51941079336041c51d89f7111628726fdc0d3104a12ec7314df7935a061c54f4da3815628c2449c8931325361e142807a8b3b16743434d859b0a064c0ce89669b0b26b40cb894a9acb447c0548b389ac3447c0548a56971b2e340c88a9691532e0c0bd8a24907b0664454883c9ab73b04582497592ea27f2694c43b2285349e0c98a809a473bec4de4a2f9d822a6a452c19f135915ae452856b153122960c088a4927328c449c8a2e9a1f06440cf89a699d345c44cf4ce79a36372c2398de291a746cc46947f9835e40a43fc4c6d89e612ac6364939832e14d449c84331e0a28ca4a6c4eb0a7314e40ce8193129933960c38193153133060bd8b04997f32fc7e589aa997f064c802497b8326061c29a8a9908822a3a1e6c4d7010225ec2e083cd0f5932f622085ab13c92f265868bc912b132be2fa851d0a6a1ff43ea8ec51fe2307228dc69b0d4a146c1d34c99833a2b12253c12509ae129a616c18716a522ee06988bb10492216442801d137e292c0548f50972f26f461689be971705ec5d2437b89ae0dea35fc51f0d7d26c636a89b08ed717b40a8455b9e5e1dac856411788e2064408b855a91fb17bc2fa8b968113016c04444df89aa1b442f386ab09bd021e1048086916f23f40c888b6952b2e2c0c88a9497c70e3420446578a86195a39bc73717c531c62d98c888f7b43dc3de4c679222493a632cffd0ca523b61aa88ec98b31b547bd42c3858a0b0a629c32b20a1313e1969050989b28fc51e912d1469312628a86a5098e3a1a606cc3b032628e222fcfef0cd9038e071845e92bb25746064acb8a822b2a164c2c70591310e8948b509597152c30e48bf82b214da1b9c02f06e50dae1b588be884b2b2c6268c59084a319261ad18d18792f4e6988288961b06845e98b0c981b380c67383ad1bf5134e62184d2980f00ec0e84c058c0e098405a436b832223fa1b4c36906d631c25f0c5db17c12ffe303860910952fce04b8f1e97c31c048d54bd3833a1fc25e8ca75031e2d5a423c8471ae9095e2ce82571d692f366a18cd503fa36ca5b2c33106c10dde0068b6481db0ddc076480b812e08cc4054bc9832624e25a7c593082a394a586ceb30fe12aae044880780b2201a53ec227015d28462798bd0908f211c6a1459b9af2195475a85b30b35156e2ad8a08939330ec0c88b50931b0e7c2e5496d97be064456d418b928a062c4e2459b8b36106a40cc829103125764ae8dfd075e33924aec3a9075633a225cc4a9097123d65598ae103ae2c2a479cb1d1107067c4d5484783ee3352422c85d129d20be2158b1c905314cc87f41799eb205e23facd871b0a11cc68747ed841615e441441a58f3606921c3c39f070d1e5e0d78e4c806b15c401a81f7009e0eac3cb90ee8fd7082473e47e5847208323ecc6711fb50b2616484be835319740d447a78afa3f523d0c5db0cd91c6e3838e5a8d2f30c461c836f185514ae01b8e3089d34814705447d88fa189c3148ad689a741bc624843918a5124654c8a9b0b562a3a23ecb5d15c618ac5a241d983b230fa215cb1b0d4a2c521d2c9950c5226b20d3c1a718ea20bc62e428f96aa458c59841d9a05e30c20d3c697179a17b45e44163892243c20a3d1791371041e51a86a5147501460288dba81af089c7dd4051842a035c0288107085630440a38163180e04ac08b8d1482c71c8438e8725044e1e8439087251a41) (ReplayFast.packedGroup 6 0x84c38082f9020e009c2998511126a251c49b84cd13620e9c290920d0bca097471d833b128a2c9405a433b8e02196c3bb8cbd209a112c49d425d926635e4194909f128a18a476888e1086646f2109c1071b0a084c0838fc9020e065c13a89468427041c01383e8820f041c760802705bd041e0138107043a064c109421d868224446ac870719460cfc3aa8fcf067641fc787908105c22f0436c80c5215233d44bb90f51d223b8a109cec10426009c08383411222356438385330a220d140ac89031e1a10847c68c891b86188425584b10976007410e80bb1ea202741ae838306ce0df403e8c8b078a164c12e865324720bf21c1ca7723ee29e21b3c36707061b548fa8cbd14910e0e523863514a50d9e5308a5f14821a9c915435d944e28ac5148a21143e0c342ad43459d82009c08383411222356429988bb02b2240c7868f8d095612c45e0851f1c8a319467a432f865e10cc535432f94ba1104520421d843a10ec2cd421d94a210cc5254213804e041c3838213142a1d5419d8b7a8427009c0838341142e13346ac8a190a2210847c68c89141e27cc05d84330a6a1fec3fe87db1d8a41946238a0d09ca390c05589e6820f064c08380270192084c0c88a3f004e28247608a1d146608740c886d70a2218b419489c1082e1cf442787f3147613344d88f6d068a28d210ec38513ed084e0c98f8d0426009c08380c904c20c1c7608335043a2a04516889d14c61bd453f84cd23063aec6b0421d9dfa12ac0e18335004e0324130851107a20cbc1ae832906ce18b44e0873d109a3904762821d0706226c7e88a5487070c3475b869b0d4e33d428f8a5286cf298413a8a5e86bb280c13a8a00865f21e451586f50de602a44484275899a3daa064c45304ea12ec09d80c884eb034c0ab8c56843b14441d384c9065e11e2109cf8d004e21d450d887713e63b04503833508421bd450789c101522832083c19304ea0e140c88275147228fc28889f70426287440a8853011a087408343458d3642aa109c21304eb3b0403f802704ea420c2558bc1107e21aa13acec100fe009c2998159066a1c0421081c3212a18cc17b88db0d2203947d0809f241a2f02072d23f2129009e0c9802681c70d9c7ac83830c8d009e02a8191179201540c88a3b099a21fc43e815901c614441a28701037637b450e86d501ca0d3447285d3004e1eac13c821f1472041c3ff87f3235a27440558527146222f421d91f881cb01540c88a3b068a06ec50e80e31bda27dc1ae8a3f01ca09d21a2c055032221fc43e80e3068a0d344fc434580aa064451e8a3f00aa064451d86d10de6133443f887d01c614441c2821313ee28741948625084639b451984271b4504be8a982ac820f3c1c49c40e38e0a01541c281930322015451d8a3f020e064402a89f701c628741d180e580aa064443f887d02b22f240728a31138228cc2298e6c81cb0ca436884cd0a46181c0978e3514661a6c31680e50e79041e0c88055147e27dc0718a1d065228ec4f58a3d020e0c3c0ca8bc90d36222a071c34501c5041e0c889eb147a0c3c51f8a3b189a157408343a380aa0e141d1452d89e63be21d1c52d07461c161a68978874706ec02a875d1eee0e8a296c0550ebe293402a819113d6064c296455d8632038a296c191147227dc51d8a3d147e18a441e43a3832609d62888191147227dc50e8a3f146a205436b86290652130c13a438583223e345e4427590a63b440468441127108762668a3a81c7056476d8f3504ea34ea02ac2d9070a14b402a833d0aba0e8c3828757205a182483e88e90d6a0aa415382a120da16440d7821d014a49b48ef91610d0a16648e780e304d91c160c983850a5a015443d83a3a47a157419e83a280ab0e1438280551ab209846c240558e0a0e1402a819311562a02382c52d070a1c143ab860920fa0cd41508c3690f701547e4452d870a14b47c6805513fe1d5c4c2452d910a01541c28159066a14b4693875710f522161c287050eae056419a887b8e020bdc17c82a10e56236c769470585a6015419a81ed032628ac50189e1056b075c092c3291aed015616c82b505a60e1480b83350a2204945a4821b20e212143788055099a0a8414f829d047617a469083a70d4a1c447628193105a4124374405583260ad40ac8c4b00a904960c98385056a405c0ac8c4b1b0a0e1415a815918960cd41698705099a15748c5819711261f9c77e8ba118ce0e9c255893f024a1f8c49e8427195d0ad60c982b48a5b1d5452642b5870a22ac16c887b05a64124442852d145a278c6c28a0503ae133419a918b02b2108437a8efd14c6003c6b081310ff61ea415a826f113114b643d82d3110a412437982d3032e3bf409887e7074e2254499890b126e0ca43fb87b10a59225677e84ab066a32248c581590dea03140928895054222660539042912b010c246489193ea288450f862d13e12216183925090f729fc37982d910e3280453f82d313be28a41e883290a5a21b64278ef31dfa04c43fb41c983920494156486b867a420c6368c4a8747029c6334385832e0e1422483412316295c0c9894511222a521c2c19703260b642248a57070a0b4c28883a310d6251c49b892f243a24fa435c3a3003a23b21c2c2d90892295c169886b128e24cc49b892f099a239478686d5235a075c1378131070921ae224834103da)) (q (ReplayFast.packedGroup 6 0x26aa05fc337221a053c05f8a9b017e053c54b814f00f60b5c0058a8b15322a7436a86a70a1e47d48f98cb3084610cc5478a911526135c1c980d8817f053c05f8b53029e21ba05fc3370e0e053c03d82d905ae002c05f821b0b3630041798e390ab61a5426b8ff70c4219340b38b0516a226945938529167902fe3838337029e01ec16c82d702ce065c26a813323162c1456d8b5511821b5419386a7230620ac3c387a9056609bc17982f7029a056c0b48183017e257c59e8dad1b8a1e8c143912304660a3c6b14197829e26920b3c18709d6269c4cc89ab0daa1a9c65980ab133d053e00581670a421c0484f87bf029e065c03d82d905ae15541998335174a130402845558db2462c00581670e02053c0cb82d905ae37b471d859b11ae056c0b18bd50aa91b6600581670a421c0484f87bf029e065c16b86d918e62fac63d8ba514e2307c40a86d70652056409a884f1e2e0bda36cc1670f7e0b640cb805100161484380909f029e01ec16b84c102b21a8617b85c385b2247c00544c1a08e270c5c18b7517522e8c09a8329102a213c3f98ef30d4213620b3c14f032e01ec0b38335066e1cfc4e14167a316053c0cb807b05b2059c10a830d174e29cc490835d93f224320b3d10d02cd006610e801882cf1c1c0a7819700f60b6416b800b02ce086c324859b1692300471c855b174a2e9c5d1854509ae0c343538b930b8616ac704416782ce053c0cb807b05b20b5c005818f06ba02444c4863511c90d760c784d506ba142428f8f2d098218d4443898b12fa22e418686a70daa1daa260cb830daa130231ac7070c66108480a44c1974e2e8c5ca830d23950d76383846906ba058c0ac88e50c662764109901486bb11a42608ffd06ba2e0c2e989030842394a1aec69b09aa3db44168ec5015627645d38ba306ba2e52260c1150e0e156c2558efd174e0c343538d2d02fb00fc3cf4167829e065c03d89c314e629c4472830d0d4e3c340868db8829f065c16b800b02ce14843df8701213e18d418c833306be3bbc583869b02f6053c5388a6f144a29d452789fd209240ac09b817d0f12213c4a18a5b0fe61ba43738f0b0982169452180811f2518d60bd918b0016059c2908701213e1efc0a78165032e0b6416b8a7114de28944478a752092058c2ae89fd1c76166c0ad8f6717aa34822aec32b026e205442788530fe63bcc3c58f0b056605a4521826f017602fc4448fa714b5059e0cb807b05b2059c19b855c82cf059c886819700f60b642aec2150a770c345b9416786c21d640bd918b02ca065c03d82d905ae1c1c0b18a730122325c512830d0d4e14ec0b3832713fa166c81d8cff02b6306229dca731bf214ec6fa80ab224514ee53785ed0156293a0cbc07b004e14ec0cb83370ab9065e29d802700f60b5c0c08635004e065c323ced7197d18d6886855c832f009c0c981970ad602444db892d0daa32cc05589bc8b37086c81d82f302b63a9a2aeccbf0a9f024413a90788a77009c16b800b0a421efc380909f0302153c34d8193032e14ec055892c8a9f06042a7800b0a421c0484f87bf05b20b5c2ad84d7004e14440c9856b0122412465e89ba8ab7345c73f8cf48aab14846908e348a9f002c2908701213e1efc16b835f1dde2c1c34d81810a77009c28881930ad602444de90491fbd139602180b086f7172c36e854106f5122e199821b090a41c4150829f053a122c247823b09ae1632261c3330e92086c242907105420a7c14e848f226e122c11d80430e0e0dc41fe912686d3462c83d405780ae03fc1b490e288f3135c16c86dd0a823f9c8d8837b8dba02e41bd43a3890a41c4150829f053a123c2458bfd0afa135c8cd4383886e2792031c19700c50df6291919280c70df40c08062823b029c05090d121c5018e1c183a7023a0e8c130910300c50e8e01381930746024208ec3a707061064005811d004e064c2b580911e4a26ba20cc0272115018e26180270326018c83c438386fa0e0c20c844b8eaa2eb220cc26108f10e1635284e487070e0c1bec18106f90e0e1c1818105a60e9c01384190ad60b6422586d520f21efc1c286a51e76459c29d8cb308662e5a29dc6d5004e3cec81c89cb136626bc19b870703ae168c0b08d748707060416983a70986009c28882d9032627144e383d1135e14ec65e85ad13762794219843b070514ee01389c5138e009c0c989b713660ca42cf8d87135d139675e8161032911e61d3802720f202443f38cbe8897009c8394419804e42121d1c9b5136226da1c2c02717090e0e691836686fb009c0c9892c86cf009c0c98181137d0d761868f2e868b153c2aa865108310cfe72f88ba86773c1c22085af20b109760699234849b0cf463341518a0a13cc67e84450e61041e32e8dd4804f06440838bc90326009a00cc341067e1d5483f874b0c7a00643f788e4816b12a436c853a804f041c01380b50e0e35647608151067e09741268a270706285212ec027016a1c1c0a8833f1d8235640838197129224d44a389370eee47da0a8c0b5020e05440cb88ab128905460cb8150842711a48ab41518cb63b040ac8335004e02d43838dc31ab2041c2998511129224d442b8947126e0c3426686d50d4e26c48f983a723ea054449d84691e1a322477f842311c217a426b84bb233e147c1eb8841103102d60838d85032e3b041e8833502b2) (q (ReplayFast.packedGroup 6 0x3b0400c82e111ca0a743838b49066e07b44818c891dfe05643aa8163013603a420a8f31015a022c64f83519776009c558403980721e7a143c07d00f22014014827d05a109ae5ac843b1669065e21288f082fb026c048416996122a6c0298ade82c7008c00b800f003e0da2058cbbb174a307c0298bea8137026c84b809b066e056438380b10a623bf464489030962027405581630136056477e84b1120602c43838531066e322404e813f097612ac77f875511ca3b0400c82e1053a2d243d585d30f723cc420a80ad0116327c77641638136240c0ac8efd096202c43838531066e322404e80270156026c0ac8efd0962240c05887070a620cdc644809d027e12ec2558eff0eaa2394760801905c20a745a487ab0ba61ee47988415015a022c64f8844811712ec255808b24320de41e140ad8ba6087c19b918b225e02b4414409b866e026c10d82f304de1c1c81d815b02ba192480b80b1074e462c00c816305a609ec14e826b0c8a08ec310864d0a8e17a47de860102d230648c881d50bee0404211817d24ca2f340c1828702c2065a143c49b0daa289c60b8c150b5a41da0cbc5171e7240e45b987dc83072c145a889a50b5a13da0bec06321aa0e9c65f856b0d4a1d9a0b4c4af170245420b1c707013640ec0ad833704360bcc8c587ef1fee193400e80e302c60aec60c826682c702c45e040e7960a2a5c8dd8ada8137026c071c37b02c5026e00c80b101c6053c22580e70135053e932806321a9039e19b87071c3a462c2988f810b9644bc36e85790ae602ac11d85252302438c1568ec705de288c8e9871a81370d7419b870705a6168c2d6809b01ce018c5ba905f1705039e4c781691515026e19b870705a6168c04d90cb00a63304064409b80c6061c04d899881c702c45e080b10032440c09580e701c6046e0a783a281cf459488183372316172c8978a231d8e0472071c35d0d8a0e9c2d680e700c6038c544898f02363c92073c5ad1f2a3772071c3a700c6061c65f89970d5a3772058c33723161c1c00c80b111ca174c5a4821f1d820b8470e827b05420a7c05fc0bf066e3bf46448903095604fc24680e322e902fe19b918b08423bf400e861081630cdc8c58707017e0b4c881916502fa1d2410d864d20763004179801d02ba056c15d827f04ce0d4460c80e7001a3f148928461218602c20bec019017e0b4c881916502fa1b7c19b918b050e0e8c0c1819702c5060e0c189c48747437454141978b5a36cc0cb8a9716fa0c345d341978b5a188465f850f06760e8c54488a1151e191c26b8ddd22563ff40cb43a3861a422a143c28706f713ac88d900f13490a1e05f9103050e0d762b58c4314dd0a1e00c80bf05a6440c8b2817d029e188436f8337231616b41438db3064e26945aa8af10d4e3fcc419882314b2465a193c53b21150a1e64b8621030e060465f89970a1e191c19d8ddd133a44ac7fe84d7032f194c7c9807d0f7905f6383833702fa0dea0a7d0db0f923bda05fc44b017e006417084c3029e058e29c8163152d053e0a7910120b9053e00c83370e0e168c04d84eb222a014c4b440bf80320b8419b83a308961c1c2d180bf029e059e9298a8a829f00640a783370746059c0b48183a2522a620b4c16916d6418486541698f92064c2d6905f150d059e4e289b320c226ba05fc0bf019205ec0c38b04829f0cdc23c85ca819328940c08998817f0064170833707461c1c2d1809b066e0e8c00c817b030e2ab40298ada81370cdc38385a321b6014c03fc9fd03022652029c32724810066005805302b20cd400c85210e021a8200cc053029e00644d48b53118e0cd48c5819d1dfa070c30889628033014c00c8335029e01ec16b807f210e2d5c58289a516aa135409a86a7230641445fa882b065218843d48adb0436245c885407f80a60cd48c5814f05ae01fc4cc88b1033a3bf40e1861112ad01fe029833500fe086c60085c305e501fe16b82d900f6053c0298019001601fc05f8335231605642348efd1dfe070c64484ab097604fc84a809b229a20a406490e306ba1334828819d0652254a064c4cd16c6460c41a8d85011a03246b28b44817f133419a8159135a26ac8288329123a265200cc2d9017e1c1c00c40bf801623943838b490b86147c2e9821f066a462c299846905b23c3477f8c890c6618d425584bb021a156440c84e51a5d014e0a78167017e002c2908701213e1efc0a782d905ae421c0298b57160a2d444d284d502d20ccc1af8adb1dde3e2440a4169952e04dc19587010a4205a441587a91d9e0acc40a826f213a432a0b4c9a509b23c2c34d8b2709ae156a029c00b0a421c0484f87bf029e0b6416b908700a62a640b48a910876143465989e50d36124477784d706be156a0b4c7bf029e014c54f800b0a421c0484f8a9905ae2a2c2668b071f420d7c34d859b20222a1c4158ecf1029014e00585210e02427c3df814f00f60b5c0c39087099a26b44d3899910c6217c195813709d602ac4cf843b0a1a32cc78989e51da232f431286a90d3e1fec2d386270c46139c3c384e30f9a014c0b440bf829e01ec16b80bf02ce03644c78a8b152e2a7454f84cf23061a9c28786f320a22fd44168319065218847628a8722161c4410d820121d5059e54d8c2d135103660a684cd030e03620a6cb57160a26945aa84d518a503664d6899918a6) (ReplayFast.packedGroup 6 0x8dc0c1c29f05e505a63be87330f5220dc37685ad144e2a648dd8adc82bf485c64f40b180961c0413a8055238609843df8019016203a679682f3046e38d2058c14f099209bc14e805303aa1ed46438b6d179a040421180910162018c0af90cb01d205860bd91291752362c5c140e9a08e28944e18a6f0aba29d2058c183210e47f447d856a80a7132407480630162014c0bd8ba917462e0c6c58b7480a728944e1805313f903a60b480e9210e039c37685ad19ca2d42073c82b0f52039c0c390790ad62a1c6c58a8a80ab0aac025870100aa0a845e380e280ab012c02a875720f90156025805505561efc00c80e310ba25c4224894e81170a948d2405581160aac02a82a100961c0417b80bf82b2038a02ac05501170cd4071405580961c0415580e302b20bdc02a83151e650156155804b0e02038c0ac82f7053a0a7c6f682d3003207b41d3870102b20be46f6816323861efc93082370b1642c4021808b00aa282c4ba81d71a1a05843fa408b811638a4193819d017e3612193cb0515b60ca45e843158a420a7c690426b84d62d4a155c2751d82038a045c08b12cd09d600c82e084bf340c64f41c995b618a45a8417d898e0aaa09fc62909bd04de3688f3a820b338c6928d5281d326444cc898f00a6265204dc9a716b62b7420a8a268117026c4ab40739ae634fa025c04b1d82012c0be8159189601cc045890d14e5022e025817d01d201cc045833504360bcc0ac8c4b00320b8409f8137020905f60258ec102fa03a4039804b011600640e48bbd18f22fb45398c21184a48a41948ef3109e063c4c584211f5231a20e4c04b00e60cd4074918b039223e44fc8a0a83930064025807302fa097c17080e9066a462c09a86d704ea0d445d888dd1e760ca41d38f01109e1fcc77984d905661a6c137885b12e2072437a4275809605f407480730032097c19a918b06f621cc4fc897484bf29c451289db13fa0ca44368f0082fb03a4039804b0116249419a918b13f204fe92a8a7481d301cc025833501162d545ab80e904360bcc10d89a500322d4c26a813715e20b84353910517ed04de10d848b053a0e9c11d85150bd20322074c04b00e6022c00c8adb134a2d5c5aa8aad06f6356a04dc2b512a501ce025802702b2022c0398c4b013603a4098c90d135503a619a821b05e6056462580270032143c03f848b053a0e9c11d85e9019203a44d4409b82b2312c6c240738096009c04583350032089c1ac809b00fe0b4c0f6807311922d7c5708ab311ea26ac4658b0b184a133419492291b061ea477983151056213c3d984d90dda3eac2b285a90df21bdc30f40e9833a258a05fc999132a26a44d3832914f501ce00c804b004e022c04d807f05a63bf409880bf033a01cc5848adf06f62ac2039c33519120b4c00c80931dfa12ec25884ab1dfe0cd4013918b00e6228c4a780a7105101ce77e813f0386009c074841512ae029c03940e99dfa04fc0e18335231621cc8718952817f1bcc43889911332265419483a30fed02b636889868137012c0458027119e0cd48c589f91b0901fe76082e08097022c025821b015a01fc19982f3017e03a4245829d074e08ec28b85e901362ddc064c6d10de604da05fd259175101fe54b833305e609bc4d28b5716aa2d4c03f84d5160a0b4c5fb8af10c4202fa056c08b009602b4031848b04e902b665f808b00960ccc10d82f304de143c05682d309160a741d3823b0bd241e437980c91536421c09bc6a52005032603f8187019102b6025821b011600641708bf70c4202b454d8a9f026e2a22056c0ad20f104de26680bf8d4e2fd2056c091030e13345fa8647132d01fe09b832b1dea3c82025c08b0032012c03f817d24c901fe025808b003202b2025c019023632fc19382d300fe018c025808b0032060483c81930de614444e389b707a226cc434837910ce13340eb86251eca167c21180e30b4a16c44e28687137602ac1b0862104be26f44f88d8906ce058476390f71e6e344203fc01921aa022c05f807f064d0dee91483290f623f92193c04b00322d94170404b811600640259265015a05f607482d302fa2ea45d289c316ea2e0c5d39047065248a43d88e8082fb49640bd8a71019227f41bd8a7281d30854074844b064e05f45d2444b94e60c3450940e998fa0c3460840ad955a02b45a982d301d10de64db83291365012e00c811b01160de4031835f00320604225804b05a641e42348091197e064c26686f3136e26cc0eb83291eca16c44dd84d7227235da225c08b06f209d683c8091211609d465f43798032435404580bf06f201fe169807f15362a7c4c78a8715161056914832907473bcc4278f0080ff495c437818700fe03241bdd1d10f6246ea05fc0bf15390de604587590032038c05582e106be462c2878379145e2a7c4c78a8911422a4426686d10de6179c35391f517e20e9c21b84270c422a3c549844f014e1ef415f888886f3024483c818700fe13346278996815b02b45a94231861a08520bec23116f903a64d28af1152e2b6c5aa8b5709aa313a05fc187135502b654b8adb16aa039c5ab8ef3109e474204ed04702c23ce204dc0631715022e19b8361066e1c1c0b1918b003205f447285d316923b040e182e105420a7c13d80bf02fa3bf42588707066e240c64481590a620274055817d1dfa04fc25d84b10956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c0228ab90daa133418e8ac7057e061c542831509260c0c6ac89ef05b247d455b4303863a2b1c18a82bf159a0c0c345431d95920c1c562804515720afc13089ef099a0c9c5668f01109e1fcc8c1831c864f0c1c4558206863b0c1c03d8307057e2b1402289e8860f0c1c5624315857e10cc21d844115822afc7828abc860f489c4f543038a1e43ea15fc9511932264a15bc2b703222b0a15bc3a713d50aae618819116610a1e0c88b2c85030b1415f82f284eb06bc42a426b85f20ae466642679922330c0fe8c8084a31f0c6f44107820e37446ec865f1bb5041e08386630cc23782083c1071ba5050e00c8c0481cf372468c84731bb901160f58ec1008a1efc65f404585ae0b4c022833104ce462c380826b04c23b0400c8cfd039607348ca8931002a15043b4837d00c6039c1d3404585a63b0400c820704d6099c1308ec10286018c1d3856b0236011404885ad03661aac6a580b11aa1050e1338ec104ea0114198852108d2462c380826b04c23b0400c856b023602442d681b3191e352c2e5912f09ae156c1288d030dc222240a18221217509d684583090806046a133c1eb1d8232fa11fcd451a8208fc69f41eb9d8200641038ec103d60e9c386806305a61b141338045061636e2135cec11299099e35286ad15e907ae1698ec10032081c76081ea84a7116434485bd1cd10886234851f015245a20f5c1eb220608840489079008a012e185804a84671e7411541eb9d820b4c00c820705ae08cc287870d03d64594310856b0122046c2f785ad099a3d0c3338827104202343f98f1304a6456434d8647112d07ae28780190ad6024408d90790bde47642d684cd0de61b44376882d106620d47628823011a475c3888253102607aa129c97b133902163b1808484670b5c119424b90762b3a119c019040e1c342b5908b0122191c08d915b0fd108862a7908a83d72bcc55b8d2915d507a65bb8b5483af133c85e41c9982a2f941bd8bb4836f03546314197830e294a0c5cfcb14e505a622091cc82c726640138a2482c329d401389ac82bf142c2f3414f94de009c4d3413f89aa3d2a08ec813151d044626a905080ab416c0c5818700a903a63318db280eb01d4136409d83ae20541948d8b1eaa213a03ec07d06520cac5ba407da2922ea202bc7071d060be202ac19d12dd00e601c8aac80a737dc5ab404b8d4e3df201ccb5716aa2c1456d837b1349006600c80531d82046c02982d3066200e4025801900aa086c56c872106c10156029833106c200e402587bf00aa09840298ec105a6027407486b90d660cc438080190e4239c402b811115b20884053879f00fa04740bd8b7d17462e9408a85ad1a3104765388a6f13fa047489d41118d36064c0c089c7137a272c8fd89c480af39c456c82210d36029c3cf807d00ae2d4c54b8b5716a244fc56d40578222024402b907919ca061c8df8629204504464d489a7135a33a41d291be80fb058c8c585cb225e02e42cb831d0db601f4402824b1d1503a61d381110392039e0af809100ae07a2058c5c9036d0276055805480a7014c01c804b0e02006417086bd05422f1c0a7405380960154029908d160e006417080390542121435e869b04c21efc05884e100c60e9c04e8dba816313240588ce904d6421c07386e880a7006417080390542121402586bd074e0a9c34d805504c21c043df835f05ee056405580530f6a321c5b68bcd0202108c058806309c2027604e8090816313240588b5716a22b6c5a98d8b160902c68fe8091210e413202bcce5030e10ec548403980961c0401c835f0a5a094c77785210e561e3c19883352386015413087bf00320b840a78057053a08d49314057874e0cc419980570f6a07ac7f480b080af0cc419a833300ae0ab4089810500d6132404880e900c6432c0b08a6f14ea362c51240e9a10e05a40748999132a269c6c589ac81d342240a54057866a0ccc13c810500ae03fc03c87cb0b96065a01cc04b00aa462c01c8e3b043642740ad80e9057604fa0f4cabb0501057e15589a481d3012c01c8e3b1ece056c84e821b0e02058c8c5805500320b8413d80a701d204fe13380d5003a3062074c1e91ee102c608281eb001a46744824039803202c4760811b0162012c01c82bb01d1047693589c2808b0a044cb403981620b4c02580550e02470c1308019023a14842ad8e35095212ac26b82d10b9609f409f8127008a00e464f413fa34a057c247411d81620b4c02a8ec1009609843df8019074e0474088c063022205ec5d48b7d17462dd409f8ba48223284c538830314dd01f603e801d08a20d1203ec07900fa058c8c58805050e0da474182bf0221047638091c3039247f4264812b02c6462c053827504660d940808307023a201487042338e02470c155918b017603ec1a2811d019e08cc5a08b591aae2d82119c701062a3d9c17c823311be0adc3689078862b195411b823911be0adc3688ae315f21aac12242b78dda179c4158af315f20adc5764307814e0d9408e88050ddd0aae4cb89a7135226b44cf86ab23f509d60e4812b0a5609d41b280790239072657889a516ae2d4c0e484de84eb13248fe827512f61ff43ff8e410fe6024455390e70dda1b4457c4275934e26741d2833a816301548c5804b0e021efc13a8e1d0162322418380cb21c502c6025870104ea02c42908f331a42) (ReplayFast.packedGroup 6 0x54726414d802a1a4a099c0151c9d044600a8e2c81b300542af4029802a00a2056c0ad02a6006408a811101b1046600a83351dfa1bd425581c882230abc00c8115023a2694578814d02222a5c1948f8d15b502b600c8115023204744d280ad15e104761878050815b00540a9811906b2006408a8475160a02b454b80a9067102b600a86a709aa2fd43108019022a0c2c056882d1d8a1c4c2f487e916a211643418eb709b620ac62483a702220c641ac86d102660cb456d9045167a3c6c5938edf1d2616ec87441198032045406ccb55064e303a064c0c9028a036419a8015003204540a98027008a04641ac86d111761bd408e8af713562d0c0af8efd1f1a32241d384ab15c202ec28f8381101a0ca42058479165504760a98019022a01140258b7a82331b4458581eb15c9036600a80450192009c266814502a63e3419a88bb01b22c2c4578ad116021bd4316851b17e9036600a80c9028a054c19a80451f1a0b640f68027099a047406c8f01109e1fcc808851b23161bd206cc015028a054c0648027008a3e3419a82d903da047428788bb01b21b4419488a715ae2a8c77e86f523d2026c25581191de20e9a092cf010f62316208ecae111ea049206ccf8d008a009c26689991356265415e884f0fe60cd400a88610dea146c7b640c9828a03240c38153008a036408e818b0302006408a830f00c63df402289b710ce144400c81150d36146c76f89bb033215ac103836721821ffc16c87f31fd6046a103c01508b2147c23490c4830f05140a980c9008a036408e89991356263c790884f0fe6061c34d86a5074e3b7c4ce8feb05b226420c3c0451332263c790884f0fe61b4426686e881b3061c06c898e830f13347b5818a823b1b344da40c9828a081c74d8145197e143c0a986d1003204540c38193023a15ac2f78cbd01922a3c8bd83a6823b05140a98cbf030e08540c9865b02320e9c16c90d7082a2d9c8228a93043a1fcc26c8feb0239087628787ff218245ec5474215808a064c545420782a6006408a81ff809632fa0f5c6f30535054e0a98c7d1a4e2d8a0a9c01502a62d5c53a892303d600fc0bd8b03175107ae0a98b5700320454187821508ea0b4c03d8bbf14ea2d5c8238c231e760e9c2d08c51002a29d47f585b100da20cc0bd8799175207fc4358bee839300fc3f1415382a6058483c4153830e064c54f8335002a23347e84145828a317c1c28b38828b0e9426483a5028a2cc41d1801500320454598847518060b4c09b83a710d601ec0e44145874a07ac0c3819316662a4408c83a7002a011400c81150da21bcc14d802710d62bfc56a841500f62aa208cc6a508ce143c26a8019022a03c4103815303ae418c81e821d084604640a28e1b02fa032420285f305e90a6e185829a874b293c4cf8027030226f20f5c019022a196c3ac861b03d6295422e8e0f061e267a0f5c4c70cb61d6432d8019022a07ac0d385ef030e0e940138b3683d707ac264cc5d03262cda0f5c0190cb6186c70784d50da20454379830f061601ec5988aa903d6061c28785ad15fe2a448f48f6506523e342108ad6898f006432d861b0eb2045463085ef1c1e0c3c59c44c393a6291c2d789de89833b3c7f288a8882f2ca45a88b5916ba2cfc2859087082d066628e81988967096c33644af8a9245b202bc01500ad126e6d98d4b045e376224cc0190c61124e00a8b2e89231d14363448d845a3652245d0df1a8512160c0847488f312ec2558f8288eb0a14193446186160bfc58e428f9712064454841d9834e0a3c00c819103b1113e6148c2b186610bc61d444b83422f243f8431383220c4a0ccd16f033111266508f751909100e28f8d31091d05ae64488e702d61f821e8cc2b03222c9a1d2c8fd175617c45cd43a382f62e521c2c02703022e721bcc60902290d661ac837906d20e141d0c02711650e161ac837911a60da21bec19110c10de61b482fd832243920bfc1af03620bf40bf436986b20daa11dc1591999008e11d802286cb238c4538027030223421acd18b003204540d781ab06be19b21a2c33b18150d062a08e4a86772bcc0138b7f03022bca0cec19f132d02be0c88bf9004e2de2011c22b022900760ce8960802b02bc00a88c1192e228400e8022802b00540c08015004e402a00ac01520350c9e1848050815f243c48040238676216200ac01500460c9c00c80af003b108400e433b833a2192193c901004e492c45a431d866a480218dc4cb1e110c561178d52860736ec6d0822d1bc90afe11b884a856f0f54735840085371a9c35841538da239044168152843b108c35284671e5611d40a283a11c35081e36891ef0ffd039619a80e4822b0c542598115062a2dbc18a8ec11789045618a8bcf056e27bc10e8207062a0afc5e186d516de06444f58341061a322448189ed0b6604544c382fd105a09bc3d2829a857f27bc1188bc2856f0c54103821d032227ac5e78bc316de26c424c82b6840f0afc18a8bc513da08740c889eb040e063c1818972862b08740138206860f0cac1c2430385b2124a15fc21d03220b4c4f5421d932608744f58bd7043a27ac18182bf1d822ae418d8ab4843b0c1c5429237043a2b3415f8307150a48ec181421d857e0c1c54283030632190c4f78ac5008a2ae424982d9156e08745638ac9062a47da183c165040d0c0e5628ac91326)) (q (ReplayFast.packedGroup 6 0x1a0a0e2c0c5019606ac0e2833a8bbf22945ab4443833e267219dc2490676110c28180ab04a7034c06880cb0356094c24985a9027615040b9856b8e8a1962221c4590156105e2df84008677032c2ef85dd0569092624f80c5019606ac0e2c1c504910ad629990b30356124a124c02904570a9414e859082cb0594147418d851e0aac0b2c181031a2c420a7c249187d026e04d814f1389007636d80ad008a289c36e89a7026a00741d38b5d11862d642b5816515ba0ca4115882b0ff61dcc38c85a50846221c21083351dfa105c10e84ab097649ba115c045144e1b5c3d48ecf056633847d54165888615aa00ec6dd16ba1b6c0568019003a0cec04d8a990a662d640258b5b066a0564380920d05f20ad42d1409b82ca0d7200ec35d003a1b7436d80ad16ba01145ac8159110e0b64625809b155d007636d80ad0dba1af429089a70a6611a400c822b1c6a1a847c6801c8dbb02b4013835c8db71b3c36ccc0d16311b3e68780ac844f089c40b46cd844e1c12257c2270f0909d611384ae822b09d408a4253844e094a125c227049508ce11382328b17162c08a401980320452097c12f02291ac61138aca8d5f089c6fd43cd879a0452356c22722311aae1138f5a8d53089c3754021844e00821bbc22706ed1a861138be08d3f089c5f94699844e1ce234ac2271ca11a4e1138b708d17089c3ec4667844e3b9a326c227217519163d68114814b029408a4643844e31aa31acb49022918ce1138ed28c63089c8d34625844e3e72311c227204d187e11392688c3b089c7a4461b844e407230bc2270d31184e1138bd88c23089c809460f844e1e522c1c2270b05182e11391aa8c13089c4aa4601844e491a087c227021d17fe1138edc8bef089c79445f3844e35ba2f8c2271251174611385d08bd7089c92145e7844e3f6a2f1c2271d55170e11387608b7f089c41d45bda2ba04522d9c22721e516a61138e688b4f37b408a45a3844e35e22cfc22722810dfe113837e8b37089c8344567844e3e8a1c2c2270709157e8be81148abb089c88e433986720452196c32d0229156e1138ea4841b089c1064559844e39622aac2272121153e11385b28a8f089c8104545844e3fe2222c227088914ee1138f9e8a73089c85b452d844e3ba2294c2270ec9149e1138ea88a37089c72e4517844e178a28ac5ff022908e611c811483a7089c0e94237846e045211ac235022907060e08114839f089c0e741cb844e072a288c60b0229143e113861a8a17089c30e40b7844e02da112c227044913de307811489d7089c30b421b84360452050c0a10229029e0538114843f087c08a43458c2604520f6c1410dc102ae0558114834f0cc476d40ad96a207b463a89c90032045448c830f14de0d7444380ad0c36069c1a2833504390d1601b803f19d6052469540ad939207b41ae888714de05ec00c8a4507be00e405641ed94de27245a884eb02f62e8c19a815903da0ad6625888683db27243df8c77144e2fa41a2828503da01ec15a8bb883db27241a28b5102f62e8c16c81ec89d7272416983459392006408a834516a20c243df805089cf0c7c3574291852200a2260cc95193608a464643b19efe2bc218ec4731a01088604885ad06b9081e23a8aac839b08846ec41518032205c1d8831d00321c040a8829d1e5a2f1c77787310eae15fc84780e30152073a0a8c31d040e00640e681cb02a21514008828321350ec618e80190e020bcc17c829d02a10c7600c835f243e159c153829d001e1cac00c83331da6498a183d0cb00c62d9a115c7010639081e00c820705a61112103c019102e3d9c76a8206844308b46cc420785a63a6c00c8e76834b21740d241bd815208720d2c971004e253a0cace7b034900b6016814a82a7006408a8e750456025c0e180e48297320c0de40e580323e34760815901c904de0ee8e9a8233327c08d40c98bc20362056cc7b174a31e47c68019022a04741698c1f14e22fac16c837b06a100e60a280c9015a0b4c11081190072054c0568195138604dc1d3814b22f62e4a0a5c1530da2088401c819513862e0c08c8137074e0c1c5b5851f026a135446a8019022a0c3c28e86f3015a3fac2d8806d106620d47b287150fa21e0418c869b0a36052c89b820702262e7c247838f07610c1e16c80ac832b088408c803902a602b416c8019022a0c3c0bd8a2513b60cac18384c1032a0e9c415869b1fd63b7c52141198072054c11086f3015a269454b84d505b22ab408c8b0506563ebc44f8f650d360e9c2d88edf164d046616980ac807302b47c682d302320b6401c411980320454110830f02a642341af8c49074e462c08c4221815a054c0f48f8d066a0b645f68bbd05a630840f682b4802b00541104275802a09d206dc01501b5037e00a80de849b005412644e5802a1fe2270c01510d5137e00a87968943005425044db802a20a20bcc01502f1132600a8d90818f005406344c7802a39b20efc01503bd029600a80a488f300544a04467802a355222ec0150bd5105600a8526881700544084405802a3a4a1d2c01522c10e8e00a8f5884b3005412c4385802a32da1c0c0151e050d9e00a91768673005489e432d802a438a193c01510090bd600a8fc085370054741421d802a1bd210ac0150d9d07ae00a85be839300547b44199802a3cda0c5c0151e31061e00a8eea82bf) (ReplayFast.packedGroup 6 0x3ec12a8063064a096c15f8f8b06c200fc390809b05a60e6204dc2e10236327c74d82bb0511018e12a80190c96060c07d86130a1e3fbc30d83170982026c38f87270c22018a04dc0191fde130418b82550c96060c07d86130a1e187c30d80631d2e00fc14f877724c5018e00c90410452026c2618063214e1d8a031c2e103e21e0c64f899100c6276a12ac55b0031060e00c86131d120064287864b063209541b08fef0e42040480080d3064a060a18ccfef00320d7c259425580323fbc32581010c4a010c1e38425098a0c9412a8f8d02310c1e1448e9a847f0ab4144811c845308fc1148d010292331211fc23f139a052468a423f9a0a052466341f9a1a607e4114c229107107e66808149199611cc66441978826062202ac55d082d008600c802303f21c8402a8755032e008435883df034f189c0714197804607e42bd87210d821a443b540218032008c02a875503f21c842608317034e0c1c35b8021032e0f7c2338039047d065e0118019062e13040fc872100aa069c3aa857b0d3617a42858e6b0a12065c18c925b03d2387c04843198632478a0cbc02303f21c8400c83170982069c2bd850b1cd6142434d85e9012213340cb8d9b197d065e02a875520f105160a281968043006432586b70032008423343078af634c47fd8e9f095d069e0718307004607e43908055003215ec285912b050a025433c80b70c3600dc03d81a7073307c408c419798b6065c5cc430780aa1d5401181f90e421d9211fc8d9118a060448d4055804607e42bd87210032130418b82750a1e1ab41348055047e38bc20285b2847f008c0fc87210032143c1fc84c50bee410411f835c80ab006401181f90e42143c1fc84c50ace175c35687690bee130418b860f0b661684717904100aa08fe3308d9d047e36da134c7691cd6190c30c871d1d3d08fe1148d4e83f3038c0c1c02300321d9c3b68183055a0d7c03d81f90ed2348408d876320823a242e58ea30ab60e6418385ff0362006418b871d021e2ebc249807924ce08fa0fcc7550eae1d9400c80230cf241043ab866f0eda060c169876700f60d7c358861b03e23004134894b1a42046c0fc823f060d060e1af81830ed91dde3b4850f0e3a18c23b6c7671d351da639283ff0a1d1d9e00c831700461d9c30f83df0ed6043c38e87688ed70d7c17947698e0e189a3b3c2851d2e0d7c011801918023484005848b823606ce0d9848a8ecb0f7c31347638442046a06fc91101be08523b0c98100c6256a3a5c5a311b6145c0b546d38da6123a3a4c7e111b60e8a098c90d0262009c539473f8c9629f41ff80951c4e1c7432147398b460baa399c19d15cd1cbe04b86aa88330fe4325411d823a03c41f440af833a02ba08ec19d023a02be0578ae68663109c7c7411d920e098400c83310eaa1cbc20c811d181d1cbe578804516f50cc61b0807b06620b822d4c5a90cd91bde37b815e813f027c47580228e37176c30c419d8322067457842498a860922135c70104d501f6157807c8def154437b470b819a203a230c30908c11ba60d686e8819306bc06443438686462c0af82f70e1609fc06c471983621a4406c410f88de043a23ec47d00391c5627891128e0b273466246f9992a326c1168cac825304a415646f78a9a150462a46f583220c3c1848bfa84630a14118459d8b321672377cc8d193608bc65646eba2f2263a29ec53d1ba512d625a82e484e3337c1388cc48a7b08bc6a44271845e335210ccdb7045e37820edc027154900263cd876d03b609c4004853d04311ba6049806100511b7e14d82fa8dbb2c6c61e844f171d1a860c88ad48cb332a465585068ca346fc83c462780720242064c5930191177622984c68ad7304c0138afa882725fc013895887bb104c1ee444f987a009c58d42439bce367c1218d7e83db14cc0f6442f93822c4a168c6df05a10e662c9859904d10dd67c6844a866b062c8ed423b8cb610ec219828704750ade227819107a908ee87e8433185d01a61d18069005105e62f082248077071415b803b089a034c1e988250f9612ec1cc8e370ca2177453682b48077071415b865501a210bc0138191066a30cc11d8c410de600740d581590692028c8f281770e1605e451b8dfd0956193c024803b06ea164c9018c2a856f0cd415b81c5003a10bc0c88027188215ac11d8e11061e02aa2b5c6210c4e2994619442f838a00742b5862114ca3e3423e431f863e10ba2b5cf8d038a0adc0ac856b09762094917456b9bd2415c32a423b866a08ec12988f316a908ee05582b704761c0432c423b8ad6148c15b8701047519662c1849f1e9908ee39682a3047515ae7c68523056e1c04192872e866b06ac19a81bc856f0adc2b581c502a21d622b5c2b705b20d7c0d5821d1222003c072442f9e6a37f21eac3d5167a10bc59343d5888210cc591433b874605c217acb15004e30e215bc1c50eb909262a583d505e9071605580a308b206ac0e28041074609240b88e7d0a36284202ccec90202398c02c8492849311640518ec924ed071612483ff0389092612480cb035608ac24942538322009c61f42498156071427984590b5239cc2a1857904a61a0a0e2c0ab038a0924008833b02aa11bc06980d108b206ac299851b039e0adc2a085790d061a242b5821c867715fc0e78510849306ac0658492838b09240e284590416))) (q (q (ReplayFast.packedGroup 6 0x1daa044c089011e1daa070c0410afe1cfa044c08904b63fbc2ed8325035e018c1ef808f01c206f4098872106c6189a098c2ad060d04363aa826081c3096c7f78325012e018c1fc83ff07fa006453e86ab01c6322486485eb095612ec42083c5001606940708679193d02260d7825b007e1d247f78325012e018c1fc83ff07fa0f7c047801901ae04c43cf82f7050a0aa416c8e1d09fe0a6c08d9181036e12842388edf1006040404484a904da18dc08685c706ba1d8c47883d51b66352c6e48ddd1b520c3c0da856c82630f7c38387010c4d043633c866f073a119a047c021053a00640108063011e11142ae921b0015023e29d869105461c8436485bf08050086010808f0e420a8469c408f826200841af82a1021a023c00c86ef0f6e008c3488efd05e20bbc57786af063205141418e250c02054c1ae8bc10a3e084c2d0848907aa12a4184816b093615d41c2847503260cba0b5c6631b690516010810d1dfa023c00c86ef0f6e0b5c6818763093504c6010808f00321bbc3db80230c3e1aa475382bb1d820b5c12f811a811f00843aa87570046006408682a1023a3bf40b0830b01c6006404b82a12256089434886c30aea189c1ef861f0d523a9c8af8bcd023501b62e28ea30b3209b4112404585e23a7a010c04500c6008428f8d21053e3a62010c04503620d7c005806d00420bbc19282f1011e09e413e8bc0811f018c07180a907f20fc41ff8493036e040403c805b04da19bc2e387630cb101b61af89112302002c00c804500c606c40de83771f0e0fe41fe83f107fe0e9c0b582f10e0a13140fc80f7011d01160d88045053e0b641af806d026207fc0a2821d00861b4a0a2c01904e20d7c16982d900da03c40118097023608bc05b861b0056010c2538ea102c206cc2e585cd0f261d5418c81450bea052a117c2d90032046c04883df0a3e45ec71a8161007206cc3aa85ca83ff0b640118019006e1744354821d07be147c8bd80911c6a123c01c832101cb1d8c0724131804600641d381ff037a1aa409841ff8032012c04886a503fe0582025c04b1bc507fe0118097003238d429180b70086436467390d3009608bc18e4131804600640de8f8d043a1d2c0218efd1912108429284ab097603ec3ab83c5066d01b600c823301c620c402186d3074e01b471a813119ce434c387804a80db006401180970d5609c4119804301c6192c27983f702e60c6425584bb01ee0f14047806d0ec106ce138849b179a07f46a6870f1aa1012e6a8822f1b71011674c80450096038a072c5cb0935012e02283e900320114119804306be1b4c005883103660062022c35f0046025c0a980451c6a039400c84610656058483c804b0121011600c815306be10bc230832b20f201145e080910a4207fa195c01908c20d7c7cb847516ae2a5c195845f1609118600c87530eaa058404d8e0d06b9117e00c82d7091510be011809701cb2444072415380f6054c74d436792620d9a0b1c1630ad62b4c2178b1e82c7067c2ef8995134227040b1445d8c422f8a224c3db0051078e20a81e2888f009c58a426184c200e220bc99b004e28da168c35305a1104e6f782e0874b118c91284648733244429b41c380320d640e18efd0e92138474b84ab0fc6192a168c14105a10c4e57d8b1b1bfe2c3a0edc025154a076c18943738dea1184399412d8256025c293851f007e477409687070a0e1e7c1a585a286c715ec11b85f70669096612c8ec8825337946f4865f1bad00965d981911559004e0d88013004a04a21a8c56f0ae2385a1a1c1ab035e008a0fbc3f90a1d052e14290d91a9a35f41d581f71a9a35f42b8804f02950cde21283198a7a36c206dc0db083d0b860d7822306690ad61d28636852f0d2460041db83b62eca12ac097016d04660208118840f12641b041e98bc21754011408f9256023c88d892c811f250c013892a80670d8c0198373011e1f020e9c46903a6060e7f180490b0a04640c141d383a63a540f441d383a63f620fdc019089507a62238041095a128c0f48c7f079107a6104849f1ce213f4276873108d2321464d8cad1f6e112465a82971811074e0e983f903d2115c40586f883d300640c141d389f612b427684a308020f143f283c2830713fc27e84fb096213b4225853702e2032c15a4161997e07a208cc01903a60b640e7409b8c8e024435381e880c7006403180370c961aa430e809b1fde0d7c10e80208137006403186a908bd018e00c8063028612bc04d857b0a16176c69882a1023200640318143095e026c2bd850b0bb634c416982a902c1026e03180190c963fbc04d803f0c4a0afc8cc866d0031046619b82f28137018c0a1809b00321ac4325865b1fde03c430e861b03060b4c0f881191296058419b8755220e015c22e85e30ce200ac2b08705208213141d781fa82c3006403181430d62186c04d81f10c963fbc30e866d16d2008433e8229193e3e34263835102c605844eb89db13aa412489089ce8233006403181430d62186c04d82d303e2192c2578fef0c3a0c942ed8f8d01b215cc08c41839fde00641709103023a011476082890576060c19282ef068615cc64f8206830700643b6866c813700642578fef0c3e0b6403d82d70a5a0a0c5e940639fde0064287806305b2002c2968521224a348430c87210f41018e00c86130a1e3fbc325861b0306) (ReplayFast.packedGroup 6 0x22fc1c040758c7616d42ce8074808b0bbc022416b9c2a0e040ad84150d5500d628883f107fe05841fc83fd1ec218142fd8187016619b40d78097006a056c0b581b714f900d611e866d035e0f7c1c0863b0b3a373c6718d531bae360401a8de8830f02a4225416b8cda025c0808a7c82c30064031866d0bf6081a0a9c11d088a00566f980151a1505466eb814b9b9e0eac67141438392061c3ad40e587463c32048cdbb1aea33543398f7280a73f746d9403388e600ca01fc00b0db5005629d857b007e014c00a871f0e4e039430986190122176c18b86308247025c04a831709823a7a072c0150e3e1c84072846f021232ec74f40e59d2e3c448c0401580a614ec00a866d01af002c3af405381ae14ec029866c81af00fc5ff8014812311b426081af0bb60362029c7210a76005418b84c101ae014c04840d78e4215ec2a985d70bf6184424186c081230d64390857b0a160ffc1f8853b002a130418b803f01b21a3c7138507021200a41548fc480a70aa47fe40158af606bc2ed8053012e0c9428583f907e20ffc00a836301ae0f7c3ad826118de024200ac1af012e00fc29d80d70246077c26f86cb0d1a11b423f8cbb012e035c0d78015019a0392091c1af0a9a18ec2ce86c11ffa11a4059812305d606dc13641338a4248341b8824f04960c5a098c60706f2010405b80950286127c127864b1cfa06ac30181d30b822f2c040845b20aa1ca42e18395039104b633e8dba8237153c080410d8aea137c38c82f681d30c3c12940e5900e040206ac13305e605641ab40c39c4e1aaa060cfe1063502d61d18e6281632d2c1398b4c815b432c5b38193030226ca04dc209180d02260568027163101ce0398dde810b07bc325407f87d60f7203dc3750a6d01ce6f2865d1bd101b62a485570c2a0d0a029c57b00a5007e00f85a30a2e056c28340538bb613aa01ccb1706262c62010c7510e55002e00c808500161cbc1af800b006e00e4042808906860874010400581820014061402182a2006435483df0122008408680e48043006401088890d520f7c08d80ff01220434110849b077e3cb42004039801602241a1801906be01ec16b82030412083c7cb8021093600dc01c8053010203fc10e8319012205ac33185ab00e60c246d582b115f9014e0058089041200dc11980188073002c0448209006e0064119800b011200dc1af80850686006410e86a906ba02441ef810c805732b4654865d1961002e01c802b003202240a9800b00f6014c025809b0a4238d2029c019010a054c010835f111201fc015820500f6002c2d2806d00a600e404487b7068615d405887570e021acc064826d01f603540668319044600540f5842481631a6c00c809102c21b9c4168ec50fd2445c086835c80ff01b40298039005602140448153012e0064010915f00f608441af800b05b2151c0f085290202024403f845901d2149c146407f803200843db834304463cb403f807d1c6901fe3ac812d016a3fda03ec6b30d720362036c053007200ac042808902a6025c01083430032145c112854b00da126c03d821106be002c16c82d70a523e5c17b81f3020202447e2861b08460a2422c84050d3644ac1ae875300fa11d424281931cad01b600c80850112054c04b82250a2e00ac3db802106be3cb417b82d9001601ec0ad8e97051244ac3ab865709ae1684326405381c600e6015808502a6025c0108039067a002c16c81c2805702140448153012e00841a1802b0072093401f8053055a01fa029c02b010a054c0108089012e00e419e8343049a3e3400c805309e21414380870902e605d425585f310821b042ba8c9f0349014e015815300422f1a01cc0190a2e2f1a015c08902a60064138802b0e0e1c0401c869b01c61d6404880e9034e046c0b0851900d900e60428153012e0064010802b0e021c1c01c82ad01ae1d9401f801904aa021201cc08900561c04383875900720472015c11b0112054c00c82710056014c0da835c80a7038c015808502a6025c3ab87550a96008400c809101d205840d3851907be186c29381310d3644ac02982d3108607c43f988df0dcd00ae0448153003209c41af86ef0f6e008479680e3012200ac3aa875701d204340b083df0a321844098869b00db014c42187f30dce07f46a640538e261c4418786f300a500ae044808502a60064138802106be025c07180f105ee056c79682250dde1edc1a1835d0442126c2e581bd0c2202dc09891e70056010c2ba8f9b017202c4036859901f60c640a5865f0432353a0dec457015206dc08041b583d23a8c24d81fd1a9a19746a7415382a60d7c042808906863f640de880a82a7021404481b502a3006411381510c2e39cc7ec815307be0e9c0d3811b012205843aa82210d4a34741ae41b58112006416c8583036901f603e907916ce18a4328407d80fa2c120dac01905b216fc005807b08c200e42908ea10e02167a01cc09101c6006404d8161207e00e20d9cd97045a36c20d8c22d1a2502160448023003202140a2c2a70b05042e0498545019600a2074c0190eae04342fa8160811f03a46d8408581120064085861f028a008c1af81190b0a021416c808e810b3004042410b828a022401180410032147c0d885bf06fe0214085876a83630514044802302a7046415286be828b002c047c0890046010400c81cb053a)) (q (ReplayFast.packedGroup 6 0x1419280f59f160062002ccf901ea36dc203865b1b26091c317881b0eea062c00242219b6236cc1d48dae83ff07fc11043579b5e12346e5434f878e25740ad434d88b6056a1a3c5b701b10a467648290867f0a7c2198260867b06940e0822e83430e4c0ad412f825e07040898f8503f5065e0d08196844f17bc1134337884610e41114333804e0062197c18b03a10cae101801881671b3c05940e98b620732005c00b01d1035600580d482c3002c0b04133801604ca190c00b07310c7e005918e831b002c0c641978016065a18ec00b0ad50c5600587328627002c37542f580160bd2147c00b051d0c460058b8c8617002c18f4307801620ba11dc00b04750aae00582aa825f002c09742f7801625b2179c00b1bf90bc60058b90822f002c08b41478016051a174c00b0e6d0b9600588b685c7002c21542df80161d3216ec00b18890996005826485b7002c188424f8016093a16cc00b0b0d0b5e0058e4685a7002c45942bb801623fa15bc00b10f90ac60058c2e853f002c589428d80162f72144c00b14650a0e0058c3284ff002c61c427d801628da13dc00b143909b60058a3e84c3002c58b425f80162bea12ec00b1335096e0058b1c84a7002c172421980161d72109c00b17b508460058ad283a3002c546413d801626e2008c00b228a00440e891e1053a04f409741fb993e084401241ef84f61b7a044c0890307056400c41438112010c0a181c50031058e005875a8287025453e413f861e053a044c089027e146c0f7413f811204fc2c281ee827f002c1fe808907ea04fc1a185b709be002c2db8143060504fe34486830e821c043ad408987fa0224377813988d2060a044c00b07fa0fbc1fd8507049e16fc3db40398016070c10c815a8043002c20b82af0896009c12687ff0fe6136434d8021040600e438081b11e82070c2ee81628043002c20b86d5099a1ffc3f986ed09b215943fd8ecf0f5204d41cf8021046606c40fd83292452205409c84e30e7a18b41c840218016105c36a84cd0ffe1fcc37685a509b21a6c3bf87fd0faa04d42258027027e0224939845b042600847a78123162a17a40e18487066104fe00584170daa13343ff87f30dda169426c87fd089604fc012808104a6048c12e84ab1f25094e005844b0df61a6c3ea84cd004e10cc1298b1504b611cc12f8c450d9a02aa12fc4331c7d096e01280811c8211dc1b68c8b1e19094e29084d71dbe1cc48f881c30bd23cf2126c00b07420daa125c00b21d908ce0058b1f004e31020b2c00b1862070c0b2414f8016053a113c3051b69079e0f381db878e056a0a9c15303b6089a117c00b05bd089e0058c34844b0f4c111cff502b5067617f819c844313a433e895c84331a5c1b7844684270d6420541238016048c58942078016105a101c1a9069a462c36680a70439076e0cf81911351056e101800b03b6056c5c3420383b6064422141db80160f42012c00b03b60644012819f1321076e00581da83ff19e433d81e083fb36c466a83ab1b5d07ee0058bdf004e2b4a0fcc00b0ebe36ea0adc00b02b50226005808880a7014c6ba41ef80161c1c380875b024d079e2629041075e1c1203dc00b00f5078e005856283c3380467683ab1c09072e1a4821b0dee18d20d4c00b0895013600582da8067364c66a80f11b6636d43418db708b603ec7308cf91b5e013401783ad035207d47398227053a17c46dc8da71a2a040c01941a9a17206a20e1c00b1622009c15541bd911a10ec44041b780160dca0dac00b184e10ec2208b2082d7002c0b541b180160dd20d3c34f034b002c171418b801645e20c4cdbf19ae0eb46de4013801606ac0d7801282a7002c36e40b380161b6200cc5370017002c19981528017062400c800b012e02cc112400b801600641818fef031300640a9800b0666061e7b0811882a7002c1b04127802a04666dd83151bc9043e0878d148223337c1168cce821f06c468d41098bde36d2059c543023102be67d822d19ed021629181c9010a1ad43964085839204443d74063824e004e011860d02a60214031844b015e1c8438e810f07f20ff405480a30166042476f83c700f2004c014410980c6054c01180af0896061c29b40b3816611bc0848268830f0fe4262816b067e29920aac46f02aa09a20b5c2b70db5058622785ab02b730ac0138b0e824706440138c32821f008c057871d0e42112c0a980850166018c260812301523a7c1ac81090926043c2e5914f082a079c2cb80690a6d043e39083590e3a04242fe8edf23020ab43ae84b5081e07aa084c0b30212043c1564085815e008c303808482a7181c0114085824e02143ae4127801602ba042c0850ea602be3368062810b1bec765835900c6148c01184c10bfa18340c5808502a619b439080af015214c474f835902b6124c09384a105120ba414182dd0e9e1c2c533415b821e042414441538ba60622042c5d303120d6403180230df6048c05484c10a623a7c1a3916505e6015c0ad827f0222164c0f182e480eb02ac0fd4063868a008a00acf61002a018c042403581fe1a7a00ac5110cda32ec65c8045006a005408e40358a223d8433683f119760ffc01a82d90c0a17ec0d783f91c2a061a01ac0750a2219b465d8cb9008a00d40a940758a220ffc1fc83f11ec218142fd81610cda06bc65d8cb905d6025c0b58075030f) (ReplayFast.packedGroup 6 0xe2c6e7866d0072185c645404b8002148c0f7872300963f640888149021d012e0008271009601640a481dd052a34020f7c3031fb204620d9c3191fb206ca01ac5230c96148c01a87251bae36ec07d82ff026e07bc7ec821283df03d40c340358322148c10b831900b2008c01a81ef0629085e0c885231fb206cc07f81ef062a084e14e8714836706cc6e9414f842606440a7421396aa220c12d41f7836e00020f7c2ff0531057e12582f081b303640af81ee83c30d1433641df823606444c741bb9d920062035c05901562ba40118097014e0d0c0e2405980d609c401180970d5618242e886a90686016400c41838b56054a035c06b02ab046409fc32b02c503760c8813e8193058c0c3406b8dde008c12787011e66060c035815b01ba43641d683ab09360c640dd86bb0d6a38bc064859502a906ee01180970e021bbc7b38f3f074a149c07d81e081bb03741c48f3e80d7008c04b86ef00d6010c05b83ef122a0062035c1830046025c03586ef049e06ec293821703be0f1c0fb86bb019212e40aac1550e8e0b8416f87230e7107de0c1872b04321b3400c41df8046025c293864b01f6077c0f0c2ad05ce322400c41df82321bbc391821913b200620ddc7010dde093c79f86bb0d6a06ec1f584570393245407141bb80461c043d785230dde0d0c5088401078e092426485a30b260cd410c418380461c040358343030602247668f4121b21aec35a81bb02b6260c22a91b903be168a0ddc3ad0756126c33f83188307008c04b864b016e010c86c81830046025c05b804321b2192c18c83ab02b62f2c00c81bb0349060e22d815b075a126c33f811882ab086408c4133895a074c47b412d875a0d5a085c3af075233bc1168cd081ef12ec255851b041a0f0a063cdc7075a374203fcad703220a3202dc47d03220ba2000c05b0002010c1fe857d0716192c30e80b7057e025404c80ad00fe23ba056c50f0c260724099407f825a016a022c3c902b5000602d80f703c236ec00081ab008215fc24f824f003200be3b48155021604041fc81f70c3602dc38e8b3b0521000602d81e11b761da407b82130e3a00041a781fb01f60fe430d8613068a003c01784c1062e011403f81830a0d0116123804480d30b040bb404580f607cc79a80ac805f016c03d8324800307846dd805b04261c8438e876901ee00140008069193632741f880a90bb60c940d78573008a3a7c17584a108263d74063400180b607846dd82130e421c743b480f7000a1c14260831700c6184c3088229229e07d4078839f00021dbc0c5877b023606440178d42845708ec1558429043b0a0c0c88b3c842707840fc41ff808223bc05b41e181ee016c0ff815b08b646e41678bcb069e2da409340f7832e03dc20c805b80b606a202ac4f5049e015208dc2070279016e6da829903c202cc047805b023608aa0f0c2990426022410e81e1024e0b3c0ad421d8532084c044800517960872109c29904260d7434286830b8200121aec35d00460a6408d435d84260a6416785390a350b3e1a78bcb0ab10a6614c845908b6084e06e8213024e3f6418140dd8086398406e42999b760a6400c422b8c2e008a10ec1fd02b5084e0ad82130cfe07f2109c05d02b504862b9867b08ae186205cc5231c69017666a805d1b65024604480aa81170a9c04540698cf215cc38d405b9b62197c6db40538d42084a019c01701260a42002c1a9000a00941a180b900660284029806901f6006410191e10746016c0b84069800a0d0c01280b900d2048400c821d0d061d1401980a10746014c0b180910a5605c48f08f668123024416081a48243014c01280b9006600141a186e30242040400c80cb04560cb2090c025017200cc0508005068604841d180188243014c00280190a561b8c0b88203054e016e7b3816280a701a4029867f0241014e01280b9006602840028343179a014c00c852b00b609561d18290824300940028343017200cc01181210a5602840e2c0b5003106f614880188243211c6848100817301a4002803700822f3442380230cfe342493c4033800a02e4090861b068601a405b8625012e008c73986f90ab2093c00c8291095612ec25e81bd01fe19dc01941bd91de0f0c55541218a36010c06ec255004502e60348005035202ac05180a908b200640448a11038a00941a18023074605c430485f3108d01a60d480250166048400c914b0b9601a401b80f900f206f41484069a29602e402085590dc648843f680a10b2e08ac03440b9804a001406e84ab043207e442385990f4e02e48c38f6702e1037606e81bd8282069206ec025193617240028023108e342406e8177059e1d0c21e40dd8a6625ac0a091e501b90016002835c80bb0eb46d740058352001402e8c9b193a06f4055857304d3060c13441bd81660094090cdb30b5a054a02ece7d000a00dc1a2812101fe36c4059801900ba0da4126819f0379017676480a101fe00dc19683a300f201740b8910902d50d1615f80b70ed2143c18b84c10e3a389a14cc203043104860028e7d004a04843048ae9068a035a090c35f179900be6dc8daf005e345486981490532048207bcdb101ee33521aece7d06ba00941afcbaf108d0d7673e835e800b39f433c800506ba03e41afcbcd00490d76002819706ba03dc2958cd486bb19f46d840058cde19e433e8db11b66)))) (q (q (q (ReplayFast.packedGroup 6 0x1b5400c80270cb606441198219102a18a442788510fe6208c019803d02b6012c0b084d1239a1b942f481d90d361caa01ec1910032007c1198815109e3bcc3f98153013a0094194865b0432054c36a8027032209f409a8c5909b21dcc15981d50b4a00f40ee828b00a100f60d480811b761914007800a8067007c00c81910466205442787f302a6009c019827d09b21a6c76f82f51e4e053c01cc1a9001e02aa019c01f003206441198815109e1fcc0a986d51e16056a00fc19105e60c740c08166802701247f1858520aa022c63f8e791cc2135c09c81ab0026003c19e8965003e0a0413584f902ba0a6c1939134803f06ac0078235022a087c10d8909072a3a740f283270cee14bc370401b811e36d200ac05b0039004e009801b04a5004e00a8013007a003c2c58359001e01dc19680f90375006e00a8013007a003c035858a802b004c849803d001e13dc252921720aa0ef41db80150352006c04081a480371e0c26b824f08d2003c1bc82d50592009400d80790166007c0cc805511e1007e16a802501660b94478843b06d1006e00788090106006c19c4015a42e0edc01e84a5002a003c28a835900fa135c2348253045e02040f680e2802b0d6426b8469001e08bc19c900709b60062009c03d0b0a41547f1808b0135003e00a80970026003c35540158026007c01b800f004600543258a7d02860f5c4c18086802b007c37c80330026003c00a826500721bec0614039843200ce00f8015121100be33c8126803f004c007872f002602640564013805e003c00981191972192c1f881c8802700bc00f800f002a00cc39080390c96004c031860d07e20c9410c85310c92104c17783808073003c2fe864a80671c04017800f002a1bbc01187b70066179405f8506806700bc01187b70dde005471a8701003e003c30580330046038c0fd8159069215540ba40338f6e1bbc011860b043219241a580bf021900be007864b008200bc00f800f0072093c042871d07f229f42a280e1012a00cc0e9816b1949021605c800102220104007819701e615140574039893e160c01c402f801e202c1818e7d0082188c0d5800f038e0c0c32583f907fa17f404281510a9a056c01783c6803f003c063864b1016031c05b8001002a044400f81450e61031e05b800100b2047417f83090dde003c0cb864b01c609840448849122a048c34984350631007e1a186fd0dfe007c0e685010286260c096815a8173003c40540b78c0e02b6007864a81230a6c73580d8807f0f1c0ad803f078e056c0488cd9075e031a048c3a9075a336a01fcdd119ba0eac6e4402f8af207ac0e7401f8af20d1c2ac400f801e007c01780230082186c0118343002a1c0471a803f0dbd015602590f7045500be00a800f003e3f643db86ef003201ec39c874a803f003c00f8059054e02e200fc0a90146003c1a1801f0c12071200fc00f015200bc05c859b0f6e1bbc1a1801f09260054380805502021ba406681fb0b46182c200854b18360244076405580020674054800f01460d0c07d80b51d360c24197402f801e005401185831c69007e054801508de003c05c859b0f6e007c12c8018801f00bc00780370c12015405181c481331fac0314055801e00dc05b82bf0fd6005418b84c11c4e1c74336400f805e003c04b807b0c6500be009861c801f02b42c6800f005e181c05b8041024e19e433e81e6805f02b42c6815b01320fe40a880ad02b602cc04c806302a616ac054801507f2015424f860d0b1a1c8401782a503163484381861701cd03a61898191028d0266059800f015a000405b86130082056c0a9914f0b5640d2007c00f014603a40f080a301d223bc04a80930132005473e849f0afe093c8ea868b026639aa074c8ef0126028c0078017015a16340ad80150c0619f465d85a90cda373c0c580e901ea1c0c1b7818c81eb00540ab84b10e02389a074c0fd095606f2056c0e907fa0e2c021857d0c3a02dc15f8099012a23bc22d80ac81d303a42b980f5035e025c2ed86330e02048408084b90aaa153c06682e10262052c01281050cf208620a5c5db035e15cc5e585b9063e18642358cbb08f23a7a098ce7d093e16e415a81ea81eb03a430b8573062e1304336867904d103a600a83c7191603ec1fc845b0c36184c07a870101d207ec0f9806980d2006207ac3c701f603d2074c1d301d1043e2629041075208842fc8d4682170fd43e240f79c4233c41d68e1881d3010424f824f0c6100fe151859a8073005471a4035850e0ac2019d22507a645aa00ac0390a4600d400a85211fc6043c0858037007e06ac21180b701d2056c04080f700660062074c523007207bc00a8fd9006a14847f1810f0216054c104802501d20012085c42300020f1c0ad8fd902160732087c03f0a46005401a820d084607fa01fc5230c9500e600a857f0e4a14842918fe3006a13bc0208e7d0c4a00e4098815b0412052a01cc4230166179c20e822a802b00d4211852309de005408c834300b2008c325861f0c361aa404b8029020209c402190d900720eac01f815b1796094a00ac0350846148c3928015030e19b432586a901664004115404b82b606d421c82aa807308ac2a780d3066e063201ac523006a006401c81b3006a006401c87251bad00e6291864b0a4213cc07f80fb02e2199c103804b0e4a00e47c583248073) (ReplayFast.packedGroup 6 0x2ac054805701860ff401f80b70c1201d603c81bc80af01a405580a30152041c02481790d2a0c0c36383410922015c067812c80d30064032c0d11f15017e3448143024d01260078059019a04240598005024d011e1cd80cf083500ae2be8577020d005e0a5862b02d500360f1800d00260274056801103f50036009800d08d2022c01280ad012a027403e80110f76025a006c05f0116004c088809b015a003400b90f9022d005e02f808b0026026c006804720d643e482585411ece12dc0d6808b004a004c08880b3013202b404a809d00fa00443dd8bcd00463ac40508e55067600ac25f82d700ea3702006c05f0116004c04d80111d62038c034854103e206b40068065233a005c024405f8026026c2c0805f222101a6163806880bf004c0458025022202b404a809d00fa0044234805f01ae099c04bc2c90349022e0218013013a02b44568eb10142071200bc02305ce065a009c3f50086022c00b801300220e1c2c0823f035e3ac417382150031022e00b81af02a6004c00880b30b56010c1fa8589070e2a842c08145026e0ab417380df003101d60c5819080bf1af412940178022010c00b802280930ab402640138092011c0508017002501261fa8eb1008e0e1c2a481c4802700441fa8012802f15f409a40138046010c04b4011802e00440098e790b0a01247338163040208bc16880188093035c0b181ab06ce08ba01cc15b085a05aa00bc1e30156004473c81e30026053c09b80490b0a0db41c3803900be023c00b405f829e02cc6dd830102b6059421d8dd68073108c0888099016636ec180815702b605940b584cf217a17b43eb80e6802f08e434440138072004a008c1e3038201d47f1858500920e1c035824f0272022c0d284f3002206ac00c814102e6005c0b882c500be00a208bc0b301ae064c0fc4017802e045a0cbc0190642085406584e4832700940a781530b5a388a0c8c35b028d063e05980d704a10296052833e807b029401e4187814a0c1a0c0c0a505c505f6052917082f7029416e4175814a0b4a08fc0a5023d05ae052829e82c302945a3415f814a26520aec0a51349056e052826082b3029412f4157814a09720a8c0a516ad052e0528210828f02940e84109829e033408441459a0e382469982931acd04f621483cf07c21f4c3ea838d103e46bc05c413b8696015a08dc08100090456064814e814b02940c882d9023503760c58310814b064c0c882bb001605ec1888533027a053c0a98145022a0374186821b21923b040ac834903ba0a5c255813b063a157c052903104fe46140e58d1e822b063c6dd8191001605ec188813d022905160c7817b0622064400580d1034d045606b81630c7e04520a1c57f0d3104f60c8817b0622032400540dd801e037209ac3f3070d01ce03986810165036e32080da816f12ac25d80b680170bdc005826082670c3c182826081d7029c1c3408581a60402041c079010a154483380830349025e04b80ea810700dc1938083014103fe07f80b2820f041c34180b28263068404c80ae825f48240a9412d87a603c2092c68708ba02da08ac0d1022a0d547cc4123800a36ea090c11103b5047608880b28233003c0554117818a0a4208ac35501a205da078c1a10835020e0788082820304040cb409b8136065a04cc099032d04461a68196810302040cb407980f2065a055c0ab032d02a60548196821b11640cb410b889a065a07fc453032d03ee07d819681fb03fc0cb40d181a2065a03bc077032d03e607c81968197032c0cb40cf819e065a069c0d3032d03160628196814302840cb40a7814e065a051c0a3032d03d628c8fcc81e706bc05a40ed8322177a074c1170761039e286833080af462c02b40e38086042a058cead016103862b4835081b3003c0fb40cd801e06da064c00f0b4d031e007850e8187003c13a40bf801e1ab205ec00f0bc502e61e5815a816f0f0c0ad40af878a056a056c3bb02b502761de815a8137115c0ad409988a2056a04ac3b502b5023e2e0815a810302040ad40878b76056a042c3c102b501f61dc815a80f301e40ad406b89ae056a031c39702b5016e13d81911331015614481911341014613681911359012e1be82b6807b0c2c130403b801e190a019c3050001007e13c87148017002c199818b1d820c4200ec23302bd002e00580330322080c119400b8066064401e824d0246012c0cb800b029e007c39a801d001e114c069823d014e009e269863905b5002e01981910096065c00f8735003a0c7419486d7040e04d4013870d04621bcc7f2837b023a213442780251d8a1fcc3bf8ef30016054c09284d509b21dcc15981d50d361694137812e8017147438681910016307438b81c30bd200ec02c404b832200cc0c78206807b00cc0c882070066009c179862d003e1cd400e803303221b5c194873d109e21443f98ef30fbe48a4012803d029e003c0a9818f0ee631640cb85a503aa02ac0e18fed02b62f2c040801303f500f601987350e1a0ca431686d70e7a21443ef823d032200f40ad8fed0862070c0cb803b019202aa01ec033003e1cd400e803d0e1a009c118811d0de60ca431686d70e7a213c7799229004a2134762823d0322012c0e180bd183a0f340cb404b9c9206a201ec62d02a605f44d14033806606441888193027900ce0bd80e8803f0064101801f02a6)) (q (ReplayFast.packedGroup 6 0x13621f8010806b000401a404380ae0042020c04d002100fe3328010807b3a3400840378b560042019c441002100be3158010805700040b24027800200440548226802f000415540138de60452008c1e30032004400b80f913f5004600b802702fe009c0198011023a029c0808093002e039400c4011806e009c0198011002636bc000857701d5004e00080110b4a00dc01380330056004c2bb802f070d00ae013835b002e36f46e787450079004601b8017004e00fc1ad8011031201046e74011804e00cc00b8011005607ea01fc037004e00cc6d78db319aa004c1d78db08057004c015810104c609cc02f809300c23b040774037807e0db401b8017031200ec020c7451206006201fc0170b4a00fc67183ab1bae01f401ec03d02a500fe00b806902a6169401ec001031645944818167051e0c4436a850d070500de013835b1b7607f4043805c8057000401580ea802f019400b80dc805f029c020804301b200bc01f4017800201941b482ab02a200dc05d802701a6031406880cb043a0bdc191862d025e21443ef8e3d002e029c0148911000200dc06580c500ca0da4014802702a2034417b832301a60874316812f109e214405d82ab0fbe38f41e78411093a1254574838d1de62134720803d010a3de40cc81610a2611dc1b68153015a169423d40858002009c032803701a2054417b832301a60874316812f109e3bcc05d82ab10a21f7c71e83cf08220e3424e816f019603141b4802908de1034211862502da2ba4042812b000214cc03584db015e02e42ca85770022120404f82c3029902162c8826f09ce0ae4179403d88de14cc0a881131ef21644074826f02c2139c03582cb05e500de032815100ca030c7c58001004e0da401b821d007a0aac17b80b5029e1bcc39d8017019d00de07f8085006e18e40608171008f140c02340b58002009c1b482ab001e054c36880cf1f4a02d410e40cf823a040401b80a100f2095205ac085006e028405a40c381ba0196000806502f5030631c829080cb00640328027018203fc06980851d9200dc061831b0ff6067c76780ed0096057c20f83230c4204ba061c0d301fe009c078850307b60bf419d40c18182009c0cf80548183009c0cf80190362035a059c535099a054a013c01902b6036c0ac802701fe03ec0b580b313f60072059c00102ca270407140278002056c0ab84cf02ea059406d80c3018205ac069808504063b2401b80b3004d030618d87ff0f9e1ff43ea87fb0fb610dc28683cf01823fb41f280bb0c4217a408083b3020d030e000815b02ae133c0b2850d01b60564067816b223e1ffc3f981530042030c26c806b030d030e000815b019e05940ab84cf02d6447c28680db02b2030c010814e819f05d4069808501e23b2401b80790891030e00080db02b21b540b2815b0a1a05ac06783cf223e279482687fb0ffa16943ed87d507c60f941b6870f03b6046c06140e39f16052a060c0c11c79037e00082ec81b73b04002408581fe0212067c001019d00ce0078033029d035e0af849700a100be0178058819f0594213816a809337ac6dd870f1bc9005602480151bd1018e0318044819b196c0c740c78cb61622059c0db0165030e09280b2802b196c00a40bf8cb6414a05ec65b131902b609080b28157196c0fc402f805e02ca036c65b00d902a632d80c68147196c12b409d8cb605f204dc65b240d025e32d91fe812b196c49340918cb60fb2047c65b2245023632d82cc8117196c7c040898cb61952043c67f016501f633a80b280d319cc059405f8c7a02ca02bc65b0ca5013632d864e8093196c10c400183c60464000403984360122000c14f0002043406b803900020434059809b07ea02ac1fc80fd0bde03da024c13b0696203a01dcdcf19c60eb46ef403981561694000810d0166042c04d842300f6003c0a785ef0cd6207441387db011a42fc17b821d02660e3c315840909ba38ca005c2b9009900160c5814680030014000800b0156023c0438695005e0122005c001000a02ac007814f00d202cc2f780391ba602f4112800a807302ac00080b3002e029400f812c802f003c0a78033060a0204091400b801e053c6d88dd5060a005a000c0050156003c0a780a900d2002c00080b30bde36c46528ca71ba603341828573017a030c05f83ff064a00e46ea8091019e005a000c001041a00bc18c4001801e053c00080330266052c85f87fb1d9e062c0a38ec10d9a0c7415e801c8073003c0a785ef1ba602f48e280171ba9002e00280a3015602a4005808900720404106802f0686284419d8018807302ac007814f0c1200cc01c801f81a60062005c0b30156003c0a785ef000a01a400583051b6a15cc05f9052801702cc220800a800b02ac00280b3001e053c2f78057003e0ff40c18dd8803f01a405580a30076015c110801f007d00ee1928179020d007e055800f029e001405985ef00ae03341828175021e007c0128e7d0b5e376200fc24f014602ac0548077038e00a414d846f04f2007c17d803b14d100160558089007e1824055808900d2028c02f803f001e053c054800500fa01dc00c8ec9005206b4120836480bf0c940bc8682800b00fc007814f00be001403ec30502ea071202bc0ab00ae022409080b70c12398c00c40578156028c03480570102003c0ed83fd020e05e406b830280af) (ReplayFast.packedGroup 5 0x76c04d81e900f6176406e807f0486324c122400b810201e4014829b0dbe0be413c800a8013054c04a8001001200dc6ee8573017d002600080a9014e00240a7802b060202b400d85611aa206fc6e6401b815a02a411b8001010e01ec0298245048635446e68c9301c206fa004c0a9001a037c00a857d006a021c03d8053005e379a000c69b001216942ba814f02a61b9c41687d51d8a01b400d81e3000217a4054808f011a025411b82a905420b5405f807b01aa01ac38a85d309120db406d80238a320f9a000c0090036082c0aa81f50d3616940a781530dce20b42ba80a7004602fc00082770b2611c409f803301ce35ac70c842301ea068a011c0090d3616940a986e7105a008c09b814f01560c04015815b00ca015c07a40238012006c1058205041e07d414282a9027e00cc6b58d371b1a33c4027814900e1006e0048575012e02f4045803d004a078c2348ffd0b32093c1538059010604fc082400983c600240a781530046023c362813701c6029c00d80fd01f600340138031027e01ca013c14f013204fc0134031811e038c8958ffd008600e4020401b820e006c31083010056019428c80850102076c035836d017203940d0816a8047054c0f18009054e0b5401880230af6023404a8061010e033403d80fd01f600340fd81f300ce0f64063806b00c5008e0f18153054e002416a8031014e0284011807701f603cc00c40778012078c0a982a705aa00c4011806d014e028415082a9020e04fc00c8591005201dc0fd80b1014500c634d800f0056056436a808902b500260128253034a0a1415482a705420abc0a98069027e34d46b48df10062040c0198e21015215ec046806108e2176c08f8da500121de2019c14f00ca030a013c4e901ee0c04032802a802f00cc02e8016802b15f404880870445003e0078027029d004600a8010819b033400840e782520042072c13d002100060008386818f004400080c681c70424008401b8036004205fc0bf002102f605e801081bb0cdc00840538002014a06dc001031903660088001045502ae055801080db0044000806c814b029400840a9800202a400840d182d20042067c9130021028e0518010819719a400840c5902a004204ec09d0021030e000817a81833d5c008409b8002026c00840978022000404b40b5a39a004204ac01100020252057d159002102460488010811f0044000808e811b00040468010815b00440008f22813f4194008408b81160042049c00115d102266598010810f004400090c6810b3574008407d81120042034c5ad002101962f6801080c30004747801080bf10a4008405d8872004202bc43b0021))) (q (q (ReplayFast.packedGroup 4 0xc00a8017000e002c0a980371ba1002e0f1800301fa04fc01d4007802e02a400381e3014e01b40018009029e002c07e80fb003612ac03581530d4a06147318702803701b40228063097606f200bc015015200342be80871ba9005605481e3014e01b40018423002e037c00a80d8802f108c00b800b8152078c05381db016e024c03a4007801202a42f4814f0056001c043857d03c6002c02b815a801700ac28c8153030200c43fe88010faa208c2de803f016a0f3c034806b02d600940408130800f078c01585e9029e001c02e815702b6075c400882301a2054a003c14f0056146400180a9000e05ac05283cf0b7a1f543fe8030800f026406640038136175405680a903c6053c04a85730bb602fc00481530d4e1a8c04b81f5041e081434e85cf027e34f40058d53037236042c7878d0f22065429f877119a6000c003806e801735b46798d8f009e00b2004c00b105a008c013814f0012146400587fd105a00bc211805d009a036404080150036076a017c14f005e04dc18080318166056a017c2d502a649340ae84d905e5009e000813f1c2500260008db903c60022011c025015e054a00dc00b105a16943738152801701b405680a9046e3b143ea85e9029e000438981e3014e0284004851901ea017c0118711084601741b686f10016) (ReplayFast.packedGroup 3 0x30a004c19b0005001e0cf8002800b078c00f818b000e0c44001800f014e028476483690009001e001800f014e028400c819f1d92012c002c029008e0cea001c0050186056c0058003003a0d4c76c814102ee001c31080bb215e00240b5400b8002030c0ac815b000a054c02b850d00424932004c1e301a5001e061815b00ae14343ed87fb0165000e0ab80190186056c02b84cf1ede1fec76780030296004c91680cf02d5000e0628ec1063900060018001029e04fc0244003815a001c001813f1bbd001e00380030012053c0a986a500d200dc005814f027e02ac6a987c71b9d002e31080a9001a0332003c0a9046e)) (q (ReplayFast.packedGroup 2 0x1fea00bc001031603240ef401582a6057400b880110461ffc3f984cb0316077c01b8f6300b6007c0288ed90c42005200fc0010026062c0ef800f0192057a00ec099000900363ed80bb0019000e00180d70185006e0768002802f0c6c06140158196030a009c09d0185003e0608002801b027c061400b8a1a) (q (ReplayFast.packedGroup 1 0x14003801902a6006c06482f7001e007403e8010800b108c00280d88007078c00a801d002e057402a800302be002c009818b03be054c92689fb001a) (ReplayFast.packedGroup 0 0x6002400180010656)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27937 : (runProg 6 (evenMask 217) (s27937,get4 s27937 0) p27937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h64 h70 h76 h78 h88 h92 h93 h94 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1017 92),(R (R Z4976 u76 76) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1990,Z5625,Z1990,Z1990⟩,⟨Z2770,(R (R Z7781 u64 64) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z186,(R Z4090 u76 76),Z186,Z186⟩,⟨(R u93 Z1299 93),(R Z5056 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z6028 u64 64),Z2199,Z2199⟩,(R Z2888 u88 88)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4572 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1532,(R Z5131 u78 78),Z1532,Z1532⟩,⟨(R u109 Z2325 109),(R (R Z7190 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z781 16),(R Z4871 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1775,Z5248,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R Z4995 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,(R Z5700 u112 112),Z2048,Z2048⟩,⟨Z2787,(R Z7845 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z276 70),(R Z4124 u78 78),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u92 Z1337 92),(R Z5073 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2225 43),(R (R Z6466 u24 24) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2956⟩,⟨⟨Z485,(R Z4704 u112 112),Z485,Z485⟩,⟨Z1580,(R Z5157 u78 78),Z1580,Z1580⟩,⟨(R u109 Z2361 109),(R Z7239 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3195⟩,⟨⟨(R u16 Z797 16),(R (R Z4914 u76 76) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1838,(R Z5298 u112 112),Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3875,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1160,(R Z5022 u76 76),Z1160,Z1160⟩,⟨Z2066,(R Z5782 u112 112),Z2066,Z2066⟩,Z2823⟩,⟨⟨Z324,(R (R Z4172 u78 78) u112 112),Z324,Z324⟩,⟨(R u92 Z1391 92),(R Z5095 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2242,(R Z6588 u94 94),Z2242,Z2242⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z557 107),(R Z4745 u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1608,(R (R Z5175 u78 78) u124 124),Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R (R Z7411 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3239⟩,⟨⟨Z920,(R Z4931 u76 76),Z920,Z920⟩,⟨Z1883,(R Z5426 u112 112),Z1883,Z1883⟩,⟨Z2673,(R (R Z7663 u24 24) u88 88),Z2673,Z2673⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4050 u76 76) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,(R Z5040 u76 76),Z1192,Z1192⟩,⟨(R Z2099 u112 112),Z5837,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2846⟩,⟨⟨Z345,Z4388,Z345,Z345⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R Z5113 u78 78),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z6827 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 Z683 16),(R Z4764 u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R Z5191 u78 78) u124 124),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨Z2522,(R (R Z7460 u64 64) u94 94),Z2522,Z2522⟩,Z3317⟩,⟨⟨Z969,(R Z4950 u76 76),Z969,Z969⟩,⟨Z1964,Z5547,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u92 Z1029 92),(R Z4981 u76 76),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2017,Z5641,Z2017,Z2017⟩,⟨Z2775,(R Z7789 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z191 u76 76),(R Z4098 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1313,(R Z5060 u78 78),Z1313,Z1313⟩,⟨Z2203,Z6202,Z2203,Z2203⟩,(R Z2892 u88 88)⟩,⟨⟨(R u65 Z437 65),Z4624,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1536,(R (R Z5135 u78 78) u124 124),Z1536,Z1536⟩,⟨Z2329,Z7200,Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z785 16),(R (R Z4895 u112 112) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1781,Z5269,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R (R Z4999 u76 76) u124 124),Z1100,Z1100⟩,⟨Z2052,Z5754,Z2052,Z2052⟩,Z2796⟩,⟨⟨(R u70 Z286 70),(R Z4136 u78 78),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u92 Z1349 92),(R Z5080 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2229 107),(R (R Z6474 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2961⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4732,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1590,(R Z5161 u78 78),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7260 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3205⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4918 u76 76) u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R Z5306 u112 112),Z1849,Z1849⟩,⟨Z2637,(R (R Z7638 u24 24) u88 88),Z2637,Z2637⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1165,(R Z5027 u76 76),Z1165,Z1165⟩,⟨Z2076,(R Z5797 u112 112),Z2076,Z2076⟩,Z2831⟩,⟨⟨Z330,(R Z4181 u78 78),Z330,Z330⟩,⟨(R u92 Z1395 92),(R (R Z5099 u78 78) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2246 43),Z6786,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2997⟩,⟨⟨(R u16 Z576 16),(R Z4749 u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1612 93),(R Z5179 u78 78),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2510 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3260⟩,⟨⟨Z926,(R Z4935 u76 76),Z926,Z926⟩,⟨Z1887,(R Z5483 u112 112),Z1887,Z1887⟩,⟨(R Z2678 u124 124),(R (R Z7668 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3641⟩⟩,⟨⟨⟨Z139,(R Z4056 u76 76),Z139,Z139⟩,⟨(R Z1196 u88 88),(R (R Z5044 u76 76) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5845 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z349,Z4420,Z349,Z349⟩,⟨(R u93 Z1504 93),(R Z5118 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2312 45),(R Z6851 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z750,Z4768,Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5198,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7482 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩,⟨⟨Z981,(R Z4954 u76 76),Z981,Z981⟩,⟨(R Z1969 u6 6),(R Z5577 u112 112),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2734,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2734,Z2734⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u88 88),(R Z4985 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2022,(R Z5646 u112 112),Z2022,Z2022⟩,⟨Z2779,(R (R Z7795 u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z218 u6 6),(R Z4108 u76 76),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1317,(R Z5065 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2210 43),(R Z6348 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z455,(R Z4674 u112 112),Z455,Z455⟩,⟨(R Z1540 u29 29),(R Z5149 u78 78),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 Z2333 45),(R Z7214 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z789 16),(R (R Z4905 u76 76) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1807,Z5276,Z1807,Z1807⟩,⟨(R u49 Z2591 49),(R Z7566 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1120 u6 6),(R Z5013 u76 76),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z2056,(R Z5763 u112 112),Z2056,Z2056⟩,Z2815⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4144 u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1371,(R (R Z5085 u78 78) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2234 107),(R (R Z6482 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2971⟩,⟨⟨Z512,(R Z4736 u76 76),Z512,Z512⟩,⟨(R u93 Z1599 93),(R (R Z5167 u78 78) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7269,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,(R Z5335 u112 112),Z1861,Z1861⟩,⟨Z2648,(R (R (R Z7654 u24 24) u88 88) u94 94),Z2648,Z2648⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1172 u24 24),(R Z5032 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2082,(R Z5810 u112 112),Z2082,Z2082⟩,Z2835⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨Z1412,(R Z5103 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2250 43),Z6811,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u45 Z625 45),(R Z4753 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1616,(R (R Z5183 u78 78) u112 112),Z1616,Z1616⟩,⟨(R u113 Z2514 113),(R (R Z7432 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3292⟩,⟨⟨Z933,(R Z4942 u76 76),Z933,Z933⟩,⟨(R u45 Z1905 45),(R Z5501 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),(R (R Z7673 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩⟩,⟨⟨⟨Z165,(R Z4066 u76 76),Z165,Z165⟩,⟨(R Z1275 u29 29),(R (R (R Z5048 u76 76) u112 112) u124 124),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2155,(R Z5856 u112 112),Z2155,Z2155⟩,Z2869⟩,⟨⟨Z353,Z4448,Z353,Z353⟩,⟨(R u93 Z1510 93),(R (R Z5122 u78 78) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2316 109),(R Z6880 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨(R Z772 u80 80),(R Z4794 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1754,Z5223,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩,⟨⟨Z986,(R Z4965 u76 76),Z986,Z986⟩,⟨(R u70 Z1979 70),Z5590,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2750,(R Z7726 u64 64),Z2750,Z2750⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1067 u29 29),(R Z4989 u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2043,(R Z5693 u112 112),Z2043,Z2043⟩,⟨Z2783,(R Z7829 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4112 u76 76) u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1327,(R Z5069 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2214 43),(R (R Z6452 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2942⟩,⟨⟨Z474,(R Z4694 u112 112),Z474,Z474⟩,⟨Z1572,(R Z5153 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u16 Z793 16),(R (R Z4909 u76 76) u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u107 Z1827 107),(R Z5289 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1140 70),(R Z5017 u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2061,(R Z5774 u112 112),Z2061,Z2061⟩,Z2819⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R Z4164 u78 78),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u92 Z1387 92),(R Z5090 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2238 107),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨(R u43 Z532 43),(R Z4741 u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1604,(R Z5171 u78 78),Z1604,Z1604⟩,⟨(R u49 Z2491 49),(R Z7291 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z905,(R Z4927 u76 76),Z905,Z905⟩,⟨Z1874,(R Z5408 u112 112),Z1874,Z1874⟩,⟨Z2664,(R (R (R Z7658 u24 24) u88 88) u94 94),Z2664,Z2664⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1188,(R Z5036 u76 76),Z1188,Z1188⟩,⟨Z2091,(R Z5828 u112 112),Z2091,Z2091⟩,Z2839⟩,⟨⟨Z341,(R Z4242 u124 124),Z341,Z341⟩,⟨(R u92 Z1450 92),(R Z5109 u78 78),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2297 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4758 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1625,(R (R Z5187 u78 78) u124 124),Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z7443 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z953,(R Z4946 u76 76),Z953,Z953⟩,⟨(R u109 Z1930 109),Z5531,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩⟩,⟨⟨⟨Z174,(R Z4074 u76 76),Z174,Z174⟩,⟨(R u93 Z1286 93),(R Z5052 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R (R Z5866 u112 112) u124 124),Z2178,Z2178⟩,Z2877⟩,⟨⟨(R u70 Z380 70),(R Z4496 u112 112),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5126 u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 Z2321 109),(R (R (R Z7109 u24 24) u88 88) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z776,Z4830,Z776,Z776⟩,⟨Z1770,Z5237,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩,⟨⟨Z993,(R Z4972 u76 76),Z993,Z993⟩,⟨(R u70 Z1985 70),(R Z5612 u112 112),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2762,(R Z7774 u94 94),Z2762,Z2762⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 Z1023 92),(R Z4977 u76 76),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1999,(R Z5627 u112 112),Z1999,Z1999⟩,⟨Z2771,(R Z7782 u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z188 u76 76),(R Z4092 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1304,(R Z5057 u78 78),Z1304,Z1304⟩,⟨Z2200,(R (R Z6124 u24 24) u88 88),Z2200,Z2200⟩,(R Z2889 u88 88)⟩,⟨⟨(R u1 Z414 1),Z4592,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1533,(R Z5132 u78 78),Z1533,Z1533⟩,⟨(R u109 Z2326 109),Z7191,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z782 16),(R Z4878 u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1777,(R Z5253 u112 112),Z1777,Z1777⟩,⟨(R u113 Z2557 113),(R Z7531 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R Z4996 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2049,(R Z5701 u112 112),Z2049,Z2049⟩,⟨Z2789,(R Z7848 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u70 Z277 70),(R Z4128 u78 78),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1342,(R Z5074 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2226 107),(R (R Z6468 u24 24) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2957⟩,⟨⟨Z495,(R Z4706 u112 112),Z495,Z495⟩,⟨Z1581,(R Z5158 u78 78),Z1581,Z1581⟩,⟨(R u109 Z2363 109),Z7246,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3196⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4915 u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1840,(R Z5303 u112 112),Z1840,Z1840⟩,⟨Z2626,(R Z7603 u94 94),Z2626,Z2626⟩,Z3553⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3876,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1161,(R (R Z5024 u76 76) u112 112),Z1161,Z1161⟩,⟨Z2067,Z5789,Z2067,Z2067⟩,Z2827⟩,⟨⟨Z325,(R Z4174 u78 78),Z325,Z325⟩,⟨(R u92 Z1392 92),(R Z5096 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2243 43),(R Z6688 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z558 107),(R (R Z4746 u76 76) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1609 93),(R Z5176 u78 78),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7425 u24 24) u88 88) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3244⟩,⟨⟨Z921,(R (R Z4932 u76 76) u112 112),Z921,Z921⟩,⟨Z1884,(R Z5438 u112 112),Z1884,Z1884⟩,⟨(R Z2675 u124 124),(R (R Z7664 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4051 u76 76) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,(R Z5041 u76 76),Z1193,Z1193⟩,⟨(R Z2100 u112 112),(R Z5838 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2852⟩,⟨⟨Z346,(R Z4402 u112 112),Z346,Z346⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R Z5114 u78 78),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u45 Z2307 45),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z696 u6 6),(R (R Z4765 u78 78) u124 124),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),Z7464,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩,⟨⟨Z970,(R Z4951 u76 76),Z970,Z970⟩,⟨(R Z1965 u6 6),Z5550,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2725 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1030 92),(R Z4982 u76 76),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2018,(R Z5643 u112 112),Z2018,Z2018⟩,⟨Z2776,(R (R Z7790 u64 64) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R Z192 u76 76),(R Z4100 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1314,(R Z5061 u78 78),Z1314,Z1314⟩,⟨Z2204,Z6204,Z2204,Z2204⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),Z4628,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1537,(R Z5136 u78 78),Z1537,Z1537⟩,⟨(R u45 Z2330 45),(R Z7201 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z786 16),(R Z4896 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,Z5271,Z1782,Z1782⟩,⟨(R u49 Z2578 49),Z7543,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z1102,(R Z5000 u76 76),Z1102,Z1102⟩,⟨Z2053,(R Z5756 u112 112),Z2053,Z2053⟩,Z2797⟩,⟨⟨(R u70 Z289 70),(R Z4138 u78 78),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1353,(R Z5082 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2230 107),(R (R Z6476 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2962⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4733 u76 76) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1591,(R Z5163 u78 78),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7261 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4919 u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,Z5308,Z1850,Z1850⟩,⟨Z2645,(R (R Z7639 u24 24) u88 88),Z2645,Z2645⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1166,(R Z5029 u76 76),Z1166,Z1166⟩,⟨Z2078,Z5798,Z2078,Z2078⟩,Z2832⟩,⟨⟨Z331,(R Z4183 u78 78),Z331,Z331⟩,⟨Z1398,(R Z5100 u78 78),Z1398,Z1398⟩,⟨(R u43 Z2247 43),Z6791,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z589 u28 28),(R Z4750 u76 76),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u93 Z1613 93),(R (R Z5180 u78 78) u124 124),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2511 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3261⟩,⟨⟨Z930,(R Z4936 u76 76),Z930,Z930⟩,⟨Z1888,(R Z5494 u112 112),Z1888,Z1888⟩,⟨(R Z2679 u124 124),(R (R Z7669 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R Z4058 u76 76),Z141,Z141⟩,⟨(R Z1198 u88 88),(R Z5045 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5853 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z350,Z4421,Z350,Z350⟩,⟨(R u93 Z1506 93),(R Z5119 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2313 109),(R Z6852 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3076 u28 28)⟩,⟨⟨Z761,Z4774,Z761,Z761⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5203 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7485 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3337⟩,⟨⟨Z983,(R Z4956 u76 76),Z983,Z983⟩,⟨(R u70 Z1973 70),(R (R Z5578 u112 112) u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2742,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2742,Z2742⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R (R Z4986 u76 76) u112 112),Z1042,Z1042⟩,⟨Z2025,(R Z5667 u112 112),Z2025,Z2025⟩,⟨Z2780,(R (R Z7796 u64 64) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4109 u76 76) u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1324,(R Z5066 u78 78),Z1324,Z1324⟩,⟨(R u43 Z2211 43),(R (R Z6356 u24 24) u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2930 113)⟩,⟨⟨Z459,(R Z4676 u112 112),Z459,Z459⟩,⟨(R Z1541 u29 29),(R Z5150 u78 78),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 Z2334 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z790 16),(R (R Z4906 u76 76) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u107 Z1815 107),(R Z5280 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z7569 u24 24) u88 88) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1127 70),(R Z5014 u76 76),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2057,(R Z5769 u112 112),Z2057,Z2057⟩,Z2816⟩,⟨⟨(R u70 Z296 70),(R Z4150 u78 78),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1383 u28 28),(R Z5086 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2235 107),(R (R Z6484 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2978⟩,⟨⟨(R u43 Z519 43),(R Z4737 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1600 93),(R Z5168 u78 78),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7285,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3210 u94 94)⟩,⟨⟨Z894,(R Z4923 u76 76),Z894,Z894⟩,⟨Z1862,(R Z5377 u112 112),Z1862,Z1862⟩,⟨Z2651,(R (R (R Z7655 u24 24) u88 88) u94 94),Z2651,Z2651⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1185,(R (R Z5033 u76 76) u124 124),Z1185,Z1185⟩,⟨Z2085,(R Z5818 u112 112),Z2085,Z2085⟩,Z2836⟩,⟨⟨Z335,Z4214,Z335,Z335⟩,⟨(R u92 Z1440 92),(R Z5105 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2251 43),(R Z6817 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u45 Z627 45),(R Z4754 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1617,(R (R (R Z5184 u78 78) u112 112) u124 124),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3294⟩,⟨⟨Z934,(R Z4943 u76 76),Z934,Z934⟩,⟨(R u109 Z1918 109),(R Z5502 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3671⟩⟩,⟨⟨⟨Z166,(R Z4068 u76 76),Z166,Z166⟩,⟨(R Z1276 u29 29),(R (R Z5049 u76 76) u112 112),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2175,(R (R Z5863 u112 112) u124 124),Z2175,Z2175⟩,Z2871⟩,⟨⟨(R u16 Z358 16),(R Z4450 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5123 u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 Z2317 109),(R Z6882 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z773 u80 80),(R Z4808 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1755,Z5225,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3361⟩,⟨⟨Z988,(R Z4966 u76 76),Z988,Z988⟩,⟨Z1981,(R Z5593 u112 112),Z1981,Z1981⟩,⟨Z2752,(R Z7732 u64 64),Z2752,Z2752⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z4990 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,Z5697,Z2044,Z2044⟩,⟨Z2784,Z7833,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),(R Z4114 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1330 u28 28),(R (R Z5070 u78 78) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2222 43),(R (R (R Z6458 u24 24) u88 88) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2946⟩,⟨⟨Z475,(R (R Z4698 u112 112) u124 124),Z475,Z475⟩,⟨Z1577,(R (R Z5154 u78 78) u124 124),Z1577,Z1577⟩,⟨(R u45 Z2338 45),(R (R Z7234 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3185⟩,⟨⟨(R u16 Z794 16),(R (R Z4911 u76 76) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u107 Z1828 107),Z5290,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5018 u76 76) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2063,(R Z5779 u112 112),Z2063,Z2063⟩,Z2820⟩,⟨⟨Z300,(R Z4166 u78 78),Z300,Z300⟩,⟨(R u92 Z1388 92),(R Z5092 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2239 107),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2990⟩,⟨⟨(R u107 Z551 107),(R Z4742 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,(R Z5172 u78 78),Z1605,Z1605⟩,⟨(R u49 Z2495 49),(R Z7292 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z906,(R Z4928 u76 76),Z906,Z906⟩,⟨Z1875,(R (R Z5409 u112 112) u124 124),Z1875,Z1875⟩,⟨Z2666,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94),Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1189,(R (R Z5037 u76 76) u112 112),Z1189,Z1189⟩,⟨Z2094,(R (R Z5829 u112 112) u124 124),Z2094,Z2094⟩,Z2840⟩,⟨⟨Z342,Z4260,Z342,Z342⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z5110 u78 78) u112 112),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u45 Z2298 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4759 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u16 Z1628 16),(R Z5188 u78 78),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2519 113),(R Z7455 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z959,(R (R Z4947 u76 76) u112 112),Z959,Z959⟩,⟨(R u109 Z1931 109),Z5543,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩⟩,⟨⟨⟨Z179,(R Z4076 u76 76),Z179,Z179⟩,⟨(R u93 Z1287 93),(R Z5053 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R Z5867 u112 112) u124 124),Z2179,Z2179⟩,Z2878⟩,⟨⟨(R u70 Z383 70),Z4512,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5128 u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z7114 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z778 16),(R Z4833 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1771,Z5239,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3413⟩,⟨⟨Z999,(R Z4973 u76 76),Z999,Z999⟩,⟨(R u70 Z1987 70),Z5615,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2763,(R Z7776 u94 94),Z2763,Z2763⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1024 92),(R Z4978 u76 76),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2002,(R Z5633 u112 112),Z2002,Z2002⟩,⟨Z2772,(R (R Z7786 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R Z189 u76 76),(R Z4094 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1307,(R Z5058 u78 78),Z1307,Z1307⟩,⟨Z2201,(R (R Z6186 u24 24) u88 88),Z2201,Z2201⟩,(R Z2890 u88 88)⟩,⟨⟨Z429,Z4596,Z429,Z429⟩,⟨Z1534,(R (R Z5133 u78 78) u112 112),Z1534,Z1534⟩,⟨(R u109 Z2327 109),(R Z7193 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z783 16),(R Z4889 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1779,Z5257,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z7532 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z4997 u76 76) u112 112),Z1091,Z1091⟩,⟨Z2050,Z5707,Z2050,Z2050⟩,Z2792⟩,⟨⟨(R u70 Z283 70),(R Z4130 u78 78),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u92 Z1347 92),(R Z5078 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2227 107),(R (R Z6470 u24 24) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2958⟩,⟨⟨Z505,(R Z4708 u112 112),Z505,Z505⟩,⟨Z1582,(R Z5159 u78 78),Z1582,Z1582⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7247 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3198⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4916 u76 76) u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,(R (R Z5304 u112 112) u124 124),Z1841,Z1841⟩,⟨Z2628,(R Z7626 u64 64),Z2628,Z2628⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1163,(R Z5025 u76 76),Z1163,Z1163⟩,⟨Z2069,(R Z5791 u112 112),Z2069,Z2069⟩,Z2828⟩,⟨⟨Z328,(R (R Z4178 u78 78) u124 124),Z328,Z328⟩,⟨(R u92 Z1393 92),(R (R Z5097 u78 78) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2244 43),(R (R Z6781 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u16 Z566 16),(R Z4747 u76 76),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1610 93),(R Z5177 u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2508 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3246⟩,⟨⟨Z923,(R Z4933 u76 76),Z923,Z923⟩,⟨Z1885,(R Z5449 u112 112),Z1885,Z1885⟩,⟨(R Z2676 u124 124),(R (R Z7665 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4052 u76 76) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R (R Z5042 u76 76) u112 112),Z1194,Z1194⟩,⟨(R Z2101 u112 112),(R Z5843 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z2861 u64 64)⟩,⟨⟨Z347,(R Z4404 u112 112),Z347,Z347⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R Z5115 u78 78),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u45 Z2309 45),(R Z6849 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z724,(R Z4766 u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5194,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),Z7465,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3322⟩,⟨⟨Z971,(R Z4952 u76 76),Z971,Z971⟩,⟨(R Z1967 u6 6),(R Z5561 u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2726 113),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R Z4983 u76 76),Z1031,Z1031⟩,⟨Z2020,(R (R Z5644 u112 112) u124 124),Z2020,Z2020⟩,⟨Z2777,(R Z7792 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4102 u76 76) u112 112),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1315,(R Z5063 u78 78),Z1315,Z1315⟩,⟨Z2205,(R (R Z6302 u24 24) u88 88),Z2205,Z2205⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1538,(R Z5137 u78 78),Z1538,Z1538⟩,⟨(R u45 Z2331 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩,⟨⟨(R u16 Z787 16),(R Z4897 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1784,(R Z5272 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7563 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R Z5001 u76 76),Z1104,Z1104⟩,⟨Z2054,Z5757,Z2054,Z2054⟩,Z2807⟩,⟨⟨(R u70 Z292 70),(R Z4140 u78 78),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R Z1358 u94 94),(R (R Z5083 u78 78) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z6478 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2965⟩,⟨⟨(R Z510 u78 78),(R Z4734 u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1592,(R Z5165 u78 78),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7263 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4920 u76 76) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R Z5322 u112 112),Z1853,Z1853⟩,⟨Z2646,(R (R (R Z7652 u24 24) u88 88) u94 94),Z2646,Z2646⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5030 u76 76),Z1167,Z1167⟩,⟨Z2079,(R Z5807 u112 112),Z2079,Z2079⟩,Z2833⟩,⟨⟨Z332,(R Z4186 u78 78),Z332,Z332⟩,⟨Z1399,(R Z5101 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2248 43),(R (R Z6794 u24 24) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2999⟩,⟨⟨Z618,(R Z4751 u78 78),Z618,Z618⟩,⟨(R u93 Z1614 93),(R Z5181 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2512 113),(R (R Z7430 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3262⟩,⟨⟨Z931,(R Z4937 u76 76),Z931,Z931⟩,⟨Z1889,(R Z5499 u112 112),Z1889,Z1889⟩,⟨(R Z2680 u124 124),(R (R Z7671 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3649⟩⟩,⟨⟨⟨Z161,(R Z4060 u76 76),Z161,Z161⟩,⟨(R Z1199 u88 88),(R Z5046 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5854 u112 112) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2867⟩,⟨⟨Z351,Z4423,Z351,Z351⟩,⟨(R u93 Z1507 93),(R Z5120 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2314 109),(R (R Z6855 u64 64) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z764,(R Z4779 u112 112),Z764,Z764⟩,⟨Z1731,Z5207,Z1731,Z1731⟩,⟨(R u49 Z2530 49),(R Z7487 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩,⟨⟨Z984,(R (R Z4961 u76 76) u112 112),Z984,Z984⟩,⟨Z1975,(R Z5579 u112 112),Z1975,Z1975⟩,⟨Z2748,(R Z7703 u94 94),Z2748,Z2748⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1064 u29 29),(R Z4987 u76 76),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2032,(R Z5682 u112 112),Z2032,Z2032⟩,⟨Z2781,Z7815,Z2781,Z2781⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4110 u76 76) u124 124),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1325,(R Z5067 u78 78),Z1325,Z1325⟩,⟨(R u43 Z2212 43),(R (R Z6402 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z471,Z4688,Z471,Z471⟩,⟨(R Z1543 u29 29),(R Z5151 u78 78),(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z7229 u24 24) u88 88) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z791 16),(R (R Z4907 u76 76) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u107 Z1818 107),(R Z5287 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R Z5015 u76 76),Z1128,Z1128⟩,⟨Z2058,Z5770,Z2058,Z2058⟩,Z2817⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R Z4152 u78 78),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R Z1384 u28 28),(R Z5088 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2236 107),(R (R Z6486 u24 24) u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2979⟩,⟨⟨(R u43 Z522 43),(R Z4738 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1601 93),(R (R Z5169 u78 78) u124 124),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2456 u64 64),(R Z7286 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3211⟩,⟨⟨Z895,(R Z4924 u76 76),Z895,Z895⟩,⟨Z1864,(R Z5392 u112 112),Z1864,Z1864⟩,⟨Z2660,(R (R (R Z7656 u24 24) u88 88) u94 94),Z2660,Z2660⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z5034 u76 76),Z1186,Z1186⟩,⟨Z2087,Z5819,Z2087,Z2087⟩,Z2837⟩,⟨⟨Z336,(R Z4234 u112 112),Z336,Z336⟩,⟨(R u92 Z1441 92),(R Z5107 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2252 43),(R (R (R Z6820 u24 24) u88 88) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 Z657 109),(R Z4755 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1618,(R (R Z5185 u78 78) u112 112),Z1618,Z1618⟩,⟨(R u113 Z2516 113),(R Z7435 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3299⟩,⟨⟨Z936,(R Z4944 u76 76),Z936,Z936⟩,⟨(R u109 Z1924 109),(R Z5516 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3672⟩⟩,⟨⟨⟨Z167,(R Z4070 u76 76),Z167,Z167⟩,⟨(R u93 Z1281 93),(R (R Z5050 u76 76) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2176,(R Z5864 u112 112),Z2176,Z2176⟩,Z2872⟩,⟨⟨(R u16 Z362 16),(R Z4452 u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R Z5124 u78 78) u124 124),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2319 109),(R Z6883 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z774 u80 80),(R Z4821 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1756,(R Z5230 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R (R (R Z7503 u24 24) u88 88) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3388⟩,⟨⟨Z989,(R Z4967 u76 76),Z989,Z989⟩,⟨(R u70 Z1982 70),Z5594,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2754,(R Z7772 u94 94),Z2754,Z2754⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1072,(R Z4992 u76 76),Z1072,Z1072⟩,⟨Z2046,(R Z5698 u112 112),Z2046,Z2046⟩,⟨Z2785,(R Z7842 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),(R Z4118 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1335 92),(R Z5071 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2223 43),(R (R (R Z6460 u24 24) u88 88) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2947⟩,⟨⟨Z478,(R (R Z4700 u112 112) u124 124),Z478,Z478⟩,⟨Z1578,(R Z5155 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2339 45),(R (R Z7236 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3186⟩,⟨⟨(R u16 Z795 16),(R (R Z4912 u76 76) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u107 Z1830 107),Z5291,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z5019 u76 76),Z1148,Z1148⟩,⟨Z2064,(R (R Z5780 u112 112) u124 124),Z2064,Z2064⟩,Z2821⟩,⟨⟨Z310,(R Z4168 u78 78),Z310,Z310⟩,⟨(R u92 Z1389 92),(R Z5093 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2240 107),(R Z6569 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2991⟩,⟨⟨(R u107 Z554 107),(R Z4743 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1606,(R (R Z5173 u78 78) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z7398,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3236 u64 64)⟩,⟨⟨Z907,(R Z4929 u76 76),Z907,Z907⟩,⟨Z1876,(R Z5410 u112 112),Z1876,Z1876⟩,⟨Z2667,(R (R Z7660 u24 24) u88 88),Z2667,Z2667⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R Z5038 u76 76),Z1190,Z1190⟩,⟨(R Z2096 u112 112),(R Z5830 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2841⟩,⟨⟨Z343,(R Z4296 u112 112),Z343,Z343⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z5111 u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z6824 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4762 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z5189 u78 78),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2520 113),(R Z7456 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z967,(R Z4948 u76 76),Z967,Z967⟩,⟨Z1939,Z5544,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3683⟩⟩,⟨⟨⟨Z180,(R Z4082 u76 76),Z180,Z180⟩,⟨(R u93 Z1292 93),(R (R Z5054 u76 76) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2195,(R Z5868 u112 112),Z2195,Z2195⟩,Z2880⟩,⟨⟨Z386,Z4558,Z386,Z386⟩,⟨(R u93 Z1518 93),(R Z5129 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2323 109),(R (R Z7116 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u16 Z779 16),(R Z4844 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1772,(R Z5242 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3432⟩,⟨⟨Z1005,(R (R Z4974 u76 76) u112 112),Z1005,Z1005⟩,⟨(R u70 Z1988 70),Z5617,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2768,(R Z7777 u94 94),Z2768,Z2768⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R Z4979 u76 76),Z1025,Z1025⟩,⟨Z2006,(R Z5638 u112 112),Z2006,Z2006⟩,⟨Z2774,(R Z7787 u94 94),Z2774,Z2774⟩⟩,⟨⟨Z190,(R Z4096 u76 76),Z190,Z190⟩,⟨Z1312,(R Z5059 u78 78),Z1312,Z1312⟩,⟨Z2202,(R (R Z6188 u24 24) u88 88),Z2202,Z2202⟩,(R Z2891 u88 88)⟩,⟨⟨(R u65 Z434 65),(R Z4604 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1535,(R Z5134 u78 78),Z1535,Z1535⟩,⟨(R u109 Z2328 109),Z7197,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z784 16),(R Z4894 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1780,Z5268,Z1780,Z1780⟩,⟨Z2575,(R Z7537 u94 94),Z2575,Z2575⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R Z4998 u76 76),Z1095,Z1095⟩,⟨Z2051,Z5753,Z2051,Z2051⟩,Z2795⟩,⟨⟨(R u70 Z285 70),(R Z4134 u78 78),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u92 Z1348 92),(R Z5079 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2228 107),(R (R Z6472 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2959⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4720,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1589,(R (R Z5160 u78 78) u112 112),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7257 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3201⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4917 u76 76) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,(R Z5305 u112 112),Z1847,Z1847⟩,⟨Z2633,(R (R (R Z7634 u24 24) u88 88) u94 94),Z2633,Z2633⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,(R (R Z5026 u76 76) u124 124),Z1164,Z1164⟩,⟨Z2072,Z5792,Z2072,Z2072⟩,Z2830⟩,⟨⟨Z329,(R (R Z4180 u78 78) u124 124),Z329,Z329⟩,⟨(R u92 Z1394 92),(R Z5098 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2245 43),(R Z6784 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2996 u124 124)⟩,⟨⟨Z567,(R (R Z4748 u76 76) u124 124),Z567,Z567⟩,⟨(R u93 Z1611 93),(R (R Z5178 u78 78) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2509 113),(R (R Z7427 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3258⟩,⟨⟨Z924,(R (R Z4934 u76 76) u124 124),Z924,Z924⟩,⟨Z1886,(R Z5468 u112 112),Z1886,Z1886⟩,⟨Z2677,(R (R Z7667 u24 24) u88 88),Z2677,Z2677⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4054 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),(R Z5043 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5844 u112 112) u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z348,Z4408,Z348,Z348⟩,⟨(R u93 Z1503 93),(R Z5117 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2311 45),(R Z6850 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u16 Z732 16),(R Z4767 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5196,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z7481,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3325⟩,⟨⟨Z972,(R Z4953 u76 76),Z972,Z972⟩,⟨(R Z1968 u6 6),(R Z5572 u112 112),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2731,(R (R Z7685 u24 24) u88 88),Z2731,Z2731⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1035 92),(R Z4984 u76 76),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2021,(R Z5645 u112 112),Z2021,Z2021⟩,⟨Z2778,(R (R Z7793 u64 64) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4104 u76 76) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,(R Z5064 u78 78),Z1316,Z1316⟩,⟨Z2206,(R (R Z6304 u24 24) u88 88),Z2206,Z2206⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z449 65),(R Z4656 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1539,(R Z5148 u78 78),Z1539,Z1539⟩,⟨(R u45 Z2332 45),(R Z7206 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3176⟩,⟨⟨(R u16 Z788 16),(R (R Z4904 u76 76) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u43 Z1789 43),(R Z5274 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z7565 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R Z5012 u76 76),Z1113,Z1113⟩,⟨Z2055,Z5761,Z2055,Z2055⟩,Z2810⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R Z4142 u78 78),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1360,(R Z5084 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R (R Z6480 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2966⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4735 u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1593 u29 29),(R Z5166 u78 78),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7264 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z5328,Z1856,Z1856⟩,⟨Z2647,(R (R (R Z7653 u24 24) u88 88) u94 94),Z2647,Z2647⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R (R Z5031 u76 76) u112 112),Z1168,Z1168⟩,⟨Z2081,(R (R Z5808 u112 112) u124 124),Z2081,Z2081⟩,Z2834⟩,⟨⟨Z333,(R Z4188 u78 78),Z333,Z333⟩,⟨Z1404,(R Z5102 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2249 43),(R (R Z6806 u24 24) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u45 Z622 45),(R Z4752 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1615,(R Z5182 u78 78),Z1615,Z1615⟩,⟨(R u113 Z2513 113),(R (R Z7431 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3263⟩,⟨⟨Z932,(R Z4938 u76 76),Z932,Z932⟩,⟨(R u45 Z1892 45),(R (R Z5500 u112 112) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2681,Z2681⟩,Z3654⟩⟩,⟨⟨⟨Z164,(R Z4062 u76 76),Z164,Z164⟩,⟨Z1254,(R (R Z5047 u76 76) u112 112),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5855 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2868⟩,⟨⟨Z352,Z4430,Z352,Z352⟩,⟨(R u93 Z1509 93),(R Z5121 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2315 109),Z6865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z767,Z4780,Z767,Z767⟩,⟨Z1742,(R Z5217 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2531 49),(R Z7488 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩,⟨⟨Z985,(R Z4964 u76 76),Z985,Z985⟩,⟨(R u70 Z1976 70),(R Z5580 u112 112),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2749,(R (R Z7704 u64 64) u94 94),Z2749,Z2749⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,(R (R Z4988 u76 76) u124 124),Z1065,Z1065⟩,⟨Z2038,(R Z5688 u112 112),Z2038,Z2038⟩,⟨Z2782,Z7825,Z2782,Z2782⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4111 u76 76) u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1326,(R (R Z5068 u78 78) u112 112),Z1326,Z1326⟩,⟨(R u43 Z2213 43),(R (R Z6404 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2937 113)⟩,⟨⟨Z472,Z4692,Z472,Z472⟩,⟨(R Z1544 u29 29),(R (R Z5152 u78 78) u112 112),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u45 Z2336 45),(R (R Z7230 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z792 16),(R (R Z4908 u76 76) u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u107 Z1819 107),Z5288,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1131 70),(R (R Z5016 u76 76) u112 112),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2060,Z5773,Z2060,Z2060⟩,Z2818⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R Z4158 u78 78),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R Z1385 u28 28),(R Z5089 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2237 107),(R (R Z6488 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2982⟩,⟨⟨(R u43 Z531 43),(R Z4739 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1602 93),(R Z5170 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2490 49),(R Z7289 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z904,(R Z4925 u76 76),Z904,Z904⟩,⟨Z1867,(R Z5403 u112 112),Z1867,Z1867⟩,⟨Z2661,(R (R (R Z7657 u24 24) u88 88) u94 94),Z2661,Z2661⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3976 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R Z5035 u76 76),Z1187,Z1187⟩,⟨Z2088,(R Z5823 u112 112),Z2088,Z2088⟩,Z2838⟩,⟨⟨Z340,(R Z4236 u112 112),Z340,Z340⟩,⟨(R u92 Z1444 92),(R Z5108 u78 78),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2270 107),(R (R Z6821 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 Z659 109),(R Z4756 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1623,(R (R Z5186 u78 78) u112 112),Z1623,Z1623⟩,⟨(R u113 Z2517 113),Z7442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3305⟩,⟨⟨Z941,(R Z4945 u76 76),Z941,Z941⟩,⟨(R u109 Z1925 109),Z5522,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩⟩,⟨⟨⟨Z173,(R Z4072 u76 76),Z173,Z173⟩,⟨Z1283,(R (R Z5051 u76 76) u124 124),Z1283,Z1283⟩,⟨Z2177,(R Z5865 u112 112),Z2177,Z2177⟩,Z2874⟩,⟨⟨(R u16 Z371 16),Z4464,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5125 u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2320 109),(R (R Z7095 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z775 u80 80),Z4826,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1768,Z5234,Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3401⟩,⟨⟨Z992,(R Z4969 u76 76),Z992,Z992⟩,⟨(R u70 Z1984 70),Z5597,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2756,(R Z7773 u94 94),Z2756,Z2756⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z4994 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z5699 u112 112) u124 124),Z2047,Z2047⟩,⟨Z2786,Z7844,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z239 65),(R Z4122 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1336 92),(R Z5072 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2224 43),(R (R Z6464 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2950⟩,⟨⟨Z484,(R Z4702 u112 112),Z484,Z484⟩,⟨Z1579,(R Z5156 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3189⟩,⟨⟨(R u16 Z796 16),(R (R Z4913 u76 76) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1837,(R Z5293 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3874,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1159,(R Z5020 u76 76),Z1159,Z1159⟩,⟨Z2065,(R Z5781 u112 112),Z2065,Z2065⟩,Z2822⟩,⟨⟨Z320,(R (R Z4170 u78 78) u112 112),Z320,Z320⟩,⟨(R u92 Z1390 92),(R Z5094 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2241 107),(R Z6585 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2992⟩,⟨⟨(R u107 Z556 107),(R Z4744 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1607,(R Z5174 u78 78),Z1607,Z1607⟩,⟨(R u49 Z2505 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3237⟩,⟨⟨Z908,(R Z4930 u76 76),Z908,Z908⟩,⟨Z1879,(R Z5411 u112 112),Z1879,Z1879⟩,⟨Z2670,(R (R Z7662 u24 24) u88 88),Z2670,Z2670⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4049 u76 76) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,(R (R Z5039 u76 76) u124 124),Z1191,Z1191⟩,⟨(R Z2097 u112 112),(R Z5831 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2843⟩,⟨⟨Z344,(R Z4350 u112 112),Z344,Z344⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R Z5112 u78 78) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z6825 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z674 16),(R (R Z4763 u78 78) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u92 Z1658 92),(R (R Z5190 u78 78) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2521 113),(R Z7459 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z968,(R (R Z4949 u76 76) u124 124),Z968,Z968⟩,⟨Z1943,(R Z5546 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3684⟩⟩,⟨⟨⟨Z183,(R Z4084 u76 76),Z183,Z183⟩,⟨(R u93 Z1293 93),(R (R Z5055 u76 76) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z5984 u24 24) u88 88),Z2197,Z2197⟩,Z2883⟩,⟨⟨(R u70 Z392 70),(R Z4570 u112 112),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1530,(R Z5130 u78 78),Z1530,Z1530⟩,⟨(R u109 Z2324 109),(R Z7143 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u16 Z780 16),(R Z4863 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1774,Z5243,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3434⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4975 u76 76),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u70 Z1989 70),(R Z5620 u112 112),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2769,(R Z7778 u94 94),Z2769,Z2769⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27937 ok27937)
