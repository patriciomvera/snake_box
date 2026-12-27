import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1143997876692320280) (lf 57349) (lf 57349)) (node (lf 31339638579237) (lf 1004393985898496014) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 9445534687845413175316) (lf 5973385241) (lf 5973385241)) (lf 141304358887615)) (node (node (lf 2885787659) (lf 136347495694364) (lf 2885787659) (lf 2885787659)) (node (lf 16845873331) (lf 1099000916571226162) (lf 16845873331) (lf 16845873331)) (node (lf 1990891) (lf 8781695104366632828964) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 3691192343) (lf 12080021544) (lf 3691192343) (lf 3691192343)) (node (lf 8412670172895966150788) (lf 6936741458422261956616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846250155) (lf 855787287454646328) (lf 16846250155) (lf 16846250155)) (lf 3375485)) (node (node (lf 125356406513826) (lf 1116992771199860790) (lf 125356406513826) (lf 125356406513826)) (node (lf 100949364644900102929432590) (lf 846753699786588172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712130803) (lf 136350381572192))) (node (node (node (lf 1597579) (lf 3087335452) (lf 1597579) (lf 1597579)) (node (lf 64325524299797) (lf 950357388916310052) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827037) (lf 9445795896623801139220) (lf 1827037) (lf 1827037)) (lf 141304291885304)) (node (node (lf 9887797121271134789636) (lf 1134993975837786142) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 33538661785629) (lf 1153037515701092412) (lf 33538661785629) (lf 33538661785629)) (node (lf 6778560549) (lf 7674692302657953431590) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 84628054252196339615170568) (lf 17046683688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 128106595147973) (lf 9445579717244617195528) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 1153035862406725688) (lf 1957999) (lf 1957999)) (lf 107212585041944)) (node (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513262256791060552) (lf 9445615748240659480588) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 113643491687329514818043960) (lf 83569326391320))) (node (node (node (lf 13221568645) (lf 138546786959388) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1004396186532397094) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 8560054952304818077732) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 14026924173) (lf 9150395795362336374814) (lf 14026924173) (lf 14026924173)) (node (lf 69823216607263) (lf 6051162634893771505672) (lf 69823216607263) (lf 69823216607263)) (node (lf 16577798375) (lf 846770192461004842) (lf 16577798375) (lf 16577798375)) (lf 3473761)) (node (node (lf 4093878285) (lf 1117005965339246636) (lf 4093878285) (lf 4093878285)) (node (lf 13758980235) (lf 666609714423037964) (lf 13758980235) (lf 13758980235)) (node (lf 68727597867123) (lf 9445669817824467091516) (lf 68727597867123) (lf 68727597867123)) (lf 810737553727979550)) (node (node (lf 24741897609229) (lf 1004380791356112904) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771141) (lf 9445471634152094990350) (lf 134704738771141) (lf 134704738771141)) (lf 17114816747) (lf 83565836828696))) (node (node (node (lf 7305658333200028598407) (lf 100062001020956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772715033) (lf 1004407181917274154) (lf 31339772715033) (lf 31339772715033)) (node (lf 2089183) (lf 1153011673150717988) (lf 2089183) (lf 2089183)) (lf 3227941)) (node (node (lf 46732801187861) (lf 9298113863140357341214) (lf 46732801187861) (lf 46732801187861)) (node (lf 1614019) (lf 6272631650169745866760) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 9445777894319919530026) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3285391)) (node (node (lf 158331687895064) (lf 17046683694) (lf 158331687895064) (lf 158331687895064)) (node (lf 130306960662733) (lf 747674507715854348) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905641205941) (lf 8707908152260916215888) (lf 136905641205941) (lf 136905641205941)) (lf 954870335466537012)) (node (node (lf 61027123585063) (lf 1004380791624548364) (lf 61027123585063) (lf 61027123585063)) (node (lf 2023641) (lf 738671706507608084) (lf 2023641) (lf 2023641)) (lf 141304224719069) (lf 10200924184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298275989428408090648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299827) (lf 950362884998135822) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 1098959680723943444) (lf 5973286937) (lf 5973286937)) (lf 9445881521099197104318)) (node (node (lf 11476770955) (lf 16912449564) (lf 11476770955) (lf 11476770955)) (node (lf 12819259547) (lf 129757338239032) (lf 12819259547) (lf 12819259547)) (node (lf 1990819) (lf 9445795905419894161444) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 10268893319) (lf 1117002666804314152) (lf 10268893319) (lf 10268893319)) (node (lf 13490512007) (lf 846751500763332616) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 1062952873400696888) (lf 68726792233005) (lf 68726792233005)) (lf 3506557)) (node (node (lf 1368103) (lf 113263120072776) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 1062926485121597452) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783987) (lf 139648916504672))) (node (node (node (lf 1089541) (lf 112155286634524) (lf 1089541) (lf 1089541)) (node (lf 134702859460787) (lf 950362886474530852) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810587) (lf 6936723459416915230756) (lf 1810587) (lf 1810587)) (lf 3285391)) (node (node (lf 1171471) (lf 819741997224263710) (lf 1171471) (lf 1171471)) (node (lf 1423171020843745308) (lf 1153037515835310142) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 15638241445) (lf 9002857875967457067046) (lf 15638241445) (lf 15638241445)) (lf 3244369)) (node (node (lf 118757524684948) (lf 100059182383148) (lf 118757524684948) (lf 118757524684948)) (node (lf 128107668906181) (lf 8560226073697495678984) (lf 128107668906181) (lf 128107668906181)) (node (lf 139654017663206) (lf 1153051255569743928) (lf 139654017663206) (lf 139654017663206)) (lf 13086588956)) (node (node (lf 31338833158153) (lf 139651802185806) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432137) (lf 8707908114877520871436) (lf 14027432137) (lf 14027432137)) (lf 1153058410315284712) (lf 1143997876691763224))) (node (node (node (lf 11074183301) (lf 109955994992668) (lf 11074183301) (lf 11074183301)) (node (lf 34638307680295) (lf 1004407181648838694) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 801730897383931940) (lf 8389369941) (lf 8389369941)) (lf 3326223)) (node (node (lf 1155209) (lf 100066161770526) (lf 1155209) (lf 1155209)) (node (lf 12819292319) (lf 6936606350433440595976) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 1098971775351849002) (lf 16040911015) (lf 16040911015)) (lf 3309923)) (node (node (lf 1302559) (lf 16643981356) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 9002677717688710758412) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 9445777904215524180028) (lf 68727329169461) (lf 68727329169461)) (lf 918841536971112478)) (node (node (lf 59926403964941) (lf 1004393985495842824) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206549) (lf 6936741461720796839950) (lf 134705007206549) (lf 134705007206549)) (lf 2072701) (lf 954846689523728408))) (node (node (node (lf 9740205152082650513412) (lf 1144014369366392860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279119913) (lf 1044951123436044330) (lf 66524279119913) (lf 66524279119913)) (node (lf 843877) (lf 8707709969688055742500) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 117108257235091) (lf 1144001175227203614) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681079912863791333380) (lf 7674584199774221926408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 1062947375842525234) (lf 136355080077512) (lf 136355080077512)) (lf 3195253)) (node (node (lf 417827) (lf 100067638165556) (lf 417827) (lf 417827)) (node (lf 130306960629901) (lf 6567806579146423091212) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664330421) (lf 9445831971600308535400) (lf 139104664330421) (lf 139104664330421)) (lf 100066497658934)) (node (node (lf 30240126951443) (lf 1004396184787566604) (lf 30240126951443) (lf 30240126951443)) (node (lf 1728663) (lf 9002749779680795328532) (lf 1728663) (lf 1728663)) (lf 139104664527037) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 86864505847836) (lf 1335429) (lf 1335429)) (node (lf 33538930286629) (lf 1044957718626762766) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368537) (lf 8707709960891962720276) (lf 14564368537) (lf 14564368537)) (lf 70927023841401)) (node (node (lf 13624270987) (lf 1144052852273938460) (lf 13624270987) (lf 13624270987)) (node (lf 16845791403) (lf 140752454680632) (lf 16845791403) (lf 16845791403)) (node (lf 7852597349) (lf 8560054953404329705510) (lf 7852597349) (lf 7852597349)) (lf 3244349)) (node (node (lf 10671546503) (lf 1135020364117164072) (lf 10671546503) (lf 10671546503)) (node (lf 57729259987013) (lf 1098953083654176776) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639757) (lf 1044939574134423608) (lf 139104127639757) (lf 139104127639757)) (lf 3408255)) (node (node (lf 127005875298439) (lf 136352864600136) (lf 127005875298439) (lf 127005875298439)) (node (lf 1712209) (lf 7231970430594467725324) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 17047249022))) (node (node (node (lf 4630585349) (lf 136347495235612) (lf 4630585349) (lf 4630585349)) (node (lf 103915996881045) (lf 1044957720103157796) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 8560036937906308562980) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 9961593105863866925062) (lf 1134993975837818910) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548469) (lf 1071984269629177960) (lf 1548469) (lf 1548469)) (node (lf 16443547845) (lf 8560226090190170095654) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 2080612379) (lf 139646432821292) (lf 2080612379) (lf 2080612379)) (node (lf 7969930299079227113608) (lf 9445669789237164769288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144045712696983758) (lf 7674728343549600366652) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 107214597963804)) (node (node (lf 25841543503883) (lf 16912449632) (lf 25841543503883) (lf 25841543503883)) (node (lf 1728707) (lf 9445831921022773657612) (lf 1728707) (lf 1728707)) (lf 1153058410180968664) (lf 6641539518842936737816))) (node (node (node (lf 1006706695) (lf 138546786975772) (lf 1006706695) (lf 1006706695)) (node (lf 855784546461073558) (lf 1099000915765919782) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 9445534696641506197540) (lf 14832804045) (lf 14832804045)) (lf 3375385)) (node (node (lf 3422724115) (lf 109961766567966) (lf 3422724115) (lf 3422724115)) (node (lf 17114325175) (lf 6051171642093026263048) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 7674692304856976687146) (lf 1908841) (lf 1908841)) (lf 3260777)) (node (node (lf 999903581552459926) (lf 12080021550) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928551661581) (lf 738667308461096972) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434676557187076642734132) (lf 9445804925813288452156) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 13087522846)) (node (node (lf 59927477723149) (lf 1004406080123928584) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002018649834406036) (lf 7231970431693979353102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329366077) (lf 83565971079192))) (node (node (node (lf 10268778631) (lf 1135017065582231580) (lf 10268778631) (lf 10268778631)) (node (lf 11511308765289750364200) (lf 1071972721200316458) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1925349) (lf 8560145024297365651492) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 117110136316053) (lf 9298275992726942973982) (lf 117110136316053) (lf 117110136316053)) (node (lf 112713432342661) (lf 9445471630853560107016) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960491) (lf 8560136024794692288562) (lf 7449960491) (lf 7449960491)) (lf 3375481)) (node (node (lf 1466531) (lf 12080382004) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 7674611223571009454092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298276040563618382004) (lf 109964249792584)) (node (node (lf 92487031301390908245950482) (lf 1004407179904008204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023623) (lf 6567806583544469602324) (lf 2023623) (lf 2023623)) (lf 9445872513899808129212) (lf 918817893310365720)))) (node (node (node (node (lf 1335431) (lf 10603446300) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 1004407180440879124) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 9002866873271107174420) (lf 778333) (lf 778333)) (lf 141304359002361)) (node (node (lf 42334217805837) (lf 819741997224230942) (lf 42334217805837) (lf 42334217805837)) (node (lf 1126004373065121946) (lf 1062972120223285308) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7315693637) (lf 1062940778772758566) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 1677893641) (lf 138546787385384) (lf 1677893641) (lf 1677893641)) (node (lf 57729796874309) (lf 7674692286165279014920) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233612) (lf 1062957271447273528) (lf 130307833233612) (lf 130307833233612)) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 1117004865827766348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 8781496932788888633356) (lf 53331750395977) (lf 53331750395977)) (lf 66528306077753) (lf 83565970948120))) (node (node (node (lf 4630814725) (lf 100059182366748) (lf 4630814725) (lf 4630814725)) (node (lf 846776247694688404) (lf 1099000915631702052) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1663131) (lf 765702100364902436) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 13892706439) (lf 6715425577628246376478) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 1153051261945249900) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 9445777892120896274470) (lf 7449944167) (lf 7449944167)) (lf 3424599)) (node (node (lf 1269907) (lf 1144014369366392876) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443753096) (lf 9445831918823750402056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577880243) (lf 9445615774628938547260) (lf 16577880243) (lf 16577880243)) (lf 1597468)) (node (node (lf 10994736874783047434250) (lf 138555109113976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135043605) (lf 6272631653468280750094) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027) (lf 86871619387416))) (node (node (node (lf 11208302727) (lf 1116991671687872540) (lf 11208302727) (lf 11208302727)) (node (lf 1107989974220062870) (lf 122606955462698) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 1044925280483213348) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 1220629) (lf 113260301500446) (lf 1220629) (lf 1220629)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535)) (node (lf 13282128667113555558440) (lf 9445579735936314867754) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195245)) (node (node (lf 2080612377) (lf 786478) (lf 2080612377) (lf 2080612377)) (node (lf 130305886871693) (lf 8560027917512914272268) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028069) (lf 8707800059272789360708) (lf 139104933028069) (lf 139104933028069)) (lf 13087014952)) (node (node (lf 34637770743823) (lf 1044957718224109576) (lf 34637770743823) (lf 34637770743823)) (node (lf 103367511432038938879508502) (lf 8781496933888400261134) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 114852675792886373586534460) (lf 10200907800))) (node (node (node (lf 13490135177) (lf 1117005965339246620) (lf 13490135177) (lf 13490135177)) (node (lf 12819341483) (lf 1153044111562899498) (lf 12819341483) (lf 12819341483)) (node (lf 1925351) (lf 8560226089090658467876) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 954862087250813074) (lf 376872) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8412670172896167502018) (lf 8707610875103090622472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 9445588747533616136242) (lf 15906726059) (lf 15906726059)) (lf 3506553)) (node (node (lf 88255274414894044227608610) (lf 138550545711156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 61028331806735) (lf 9445498654650347634700) (lf 61028331806735) (lf 61028331806735)) (lf 2023543) (lf 116561319559252)) (node (node (lf 16308953267) (lf 1062972117002059788) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 801722101290909716) (lf 1777753) (lf 1777753)) (lf 115457138711704186634747998) (lf 9298113859841822457880))))) (node (node (node (node (node (lf 90117) (lf 136349643374616) (lf 90117) (lf 90117)) (node (lf 31339638579221) (lf 950352989393338382) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288969) (lf 846758097833099284) (lf 6510288969) (lf 6510288969)) (lf 140204310388927)) (node (node (lf 2885804043) (lf 138546787385372) (lf 2885804043) (lf 2885804043)) (node (lf 12684976283) (lf 122608163455032) (lf 12684976283) (lf 12684976283)) (node (lf 1925315) (lf 9445777891021384646692) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 3691241495) (lf 100062001020968) (lf 3691241495) (lf 3691241495)) (node (lf 5302198343) (lf 7674611221371986198536) (lf 5302198343) (lf 5302198343)) (node (lf 15772246187) (lf 882808885621522488) (lf 15772246187) (lf 15772246187)) (lf 3391869)) (node (node (lf 125355399856260) (lf 1135007169977778230) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405666967695) (lf 855760899175546892) (lf 131405666967695) (lf 131405666967695)) (lf 17114800375) (lf 136352529055840))) (node (node (node (lf 1335443) (lf 98959536488476) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 1004400584444756004) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 9445831925420820168724) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 13758472331) (lf 1144001175226744862) (lf 13758472331) (lf 13758472331)) (node (lf 68723570810925) (lf 1153044112770859068) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906709733) (lf 8560136018197622521894) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 84122774184073) (lf 1135043453861691432) (lf 84122774184073) (lf 84122774184073)) (node (lf 128106595147913) (lf 7674701293364533772296) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438094895) (lf 1062977062656868408) (lf 69826438094895) (lf 69826438094895)) (lf 13087473688)) (node (node (lf 31338833174537) (lf 13825212494) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858317001) (lf 8560226075896518934540) (lf 114912858317001) (lf 114912858317001)) (lf 113643749955258445145505848) (lf 10200776728))) (node (node (node (lf 10000375941) (lf 139646432804892) (lf 10000375941) (lf 10000375941)) (node (lf 34638441930803) (lf 122606687027238) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510321741) (lf 8707628904894762926116) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 1171593) (lf 9297969747952281223198) (lf 1171593) (lf 1171593)) (node (lf 1564855) (lf 6124949611188743929864) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 882798990016839722) (lf 15638257863) (lf 15638257863)) (lf 3490145)) (node (node (lf 6241361933) (lf 1135020364117164076) (lf 6241361933) (lf 6241361933)) (node (lf 15772278987) (lf 6936642381429482881036) (lf 15772278987) (lf 15772278987)) (node (lf 68727597867093) (lf 8707908141265799938108) (lf 68727597867093) (lf 68727597867093)) (lf 878300893987373086)) (node (node (lf 59926403964965) (lf 1004384089891045384) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 6936723447322287325198) (lf 119311307415701) (lf 119311307415701)) (lf 2089211) (lf 83565971046424))) (node (node (node (lf 1122313) (lf 12214255644) (lf 1122313) (lf 1122313)) (node (lf 66524279136297) (lf 950367284923760682) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826975) (lf 7010609514903689986084) (lf 1826975) (lf 1826975)) (lf 3260709)) (node (node (lf 83417800140907063963435012) (lf 10603986974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630403) (lf 738665109437841416) (lf 1630403) (lf 1630403)) (node (lf 136355080093924) (lf 8781713122063677227050) (lf 136355080093924) (lf 136355080093924)) (lf 3342703)) (node (node (lf 303139) (lf 1135043453861691438) (lf 303139) (lf 303139)) (node (lf 130306155323533) (lf 6936723446222775697420) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641074869) (lf 9003074071839315427408) (lf 136905641074869) (lf 136905641074869)) (lf 98966986031156)) (node (node (lf 61026049777679) (lf 1004384090159480844) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777815) (lf 6936714443421567451156) (lf 1777815) (lf 1777815)) (lf 141304224719037) (lf 810731502253277208)))) (node (node (node (node (lf 1106053) (lf 9372080980121890029592) (lf 1106053) (lf 1106053)) (node (lf 29140480991253) (lf 1004406080526581774) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 1153002877057695764) (lf 8120901657) (lf 8120901657)) (lf 9445881518900173848766)) (node (node (lf 13624254603) (lf 17046683676) (lf 13624254603) (lf 13624254603)) (node (lf 12819194011) (lf 130856849883192) (lf 12819194011) (lf 12819194011)) (node (lf 8929278100447367282850) (lf 9445831934216913190948) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309881)) (node (node (lf 12282175639) (lf 112156629106728) (lf 12282175639) (lf 12282175639)) (node (lf 15503843527) (lf 936823494652919816) (lf 15503843527) (lf 15503843527)) (node (lf 13429788191944845590604) (lf 1071960072789655608) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539325)) (node (node (lf 30239724216359) (lf 13422559304) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 1098955282677432332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880247) (lf 139651063988320))) (node (node (node (lf 872488965) (lf 113254932480028) (lf 872488965) (lf 872488965)) (node (lf 99517816152213) (lf 1004406082002976804) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 7010510435711887654948) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 43433863667727) (lf 86867861405726) (lf 43433863667727) (lf 43433863667727)) (node (lf 1423205656064065580) (lf 1153044112905076798) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 16443613413) (lf 9445579733737291612198) (lf 16443613413) (lf 16443613413)) (lf 3342673)) (node (node (lf 972861642219094152) (lf 6442827820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595131529) (lf 8707800026287440527368) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344877774) (lf 1153055653616320568) (lf 131407344877774) (lf 131407344877774)) (lf 13086605340)) (node (node (lf 57728185999397) (lf 14227865684) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912791199944) (lf 9445777877827245113356) (lf 114912791199944) (lf 114912791199944)) (lf 1153058410315284696) (lf 711652306692849688))) (node (node (node (lf 13221666949) (lf 6442827804) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 1044957720237375526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 6936777502612443775012) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 1712269) (lf 9150404802561591132190) (lf 1712269) (lf 1712269)) (node (lf 17114325175) (lf 7674476113383164837896) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 1153014971685601322) (lf 16577781927) (lf 16577781927)) (lf 3178857)) (node (node (lf 4228112399) (lf 16912449580) (lf 4228112399) (lf 4228112399)) (node (lf 59928820162629) (lf 6125057699778824273932) (lf 59928820162629) (lf 59928820162629)) (node (lf 112434676557187077582389300) (lf 8781713131959281877052) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 927848736225869854)) (node (node (lf 33538124849165) (lf 950352988990685192) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470204565) (lf 846754799298215950) (lf 134704470204565) (lf 134704470204565)) (lf 70926889558125) (lf 83569326489624))) (node (node (node (lf 79791760605869319544422404) (lf 918844280247222300) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 66524279119897) (lf 1044957720505810986) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 8781496945983028166692) (lf 942187) (lf 942187)) (lf 3211559)) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 8560027915313891016712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 1071954575231483954) (lf 1925227) (lf 1925227)) (lf 3228021)) (node (node (lf 1351843) (lf 109963242962996) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 765688906225369100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134705544077493) (lf 9445831973799331790956) (lf 134705544077493) (lf 134705544077493)) (lf 107214598307894)) (node (node (lf 63225610018867) (lf 122604942196748) (lf 63225610018867) (lf 63225610018867)) (node (lf 1827015) (lf 9445471637450629873684) (lf 1827015) (lf 1827015)) (lf 9445872513900345131228) (lf 9150404799263056248856)))) (node (node (node (node (lf 1597573) (lf 810734797835190300) (lf 1597573) (lf 1597573)) (node (lf 33538930286613) (lf 1071979316391034894) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885001) (lf 9002857866071852417044) (lf 16711885001) (lf 16711885001)) (lf 70927023841377)) (node (node (lf 11476885643) (lf 86864371712030) (lf 11476885643) (lf 11476885643)) (node (lf 855787295240175770) (lf 1004407183125233724) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7047258181) (lf 846767993437749286) (lf 7047258181) (lf 7047258181)) (lf 3277117)) (node (node (lf 12282224791) (lf 1117009263874179112) (lf 12282224791) (lf 12282224791)) (node (lf 40136939708425) (lf 1152996279987929096) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 1071961172301299768) (lf 139104127590605) (lf 139104127590605)) (lf 3441023)) (node (node (lf 100066766635142) (lf 138551887888456) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535523156041) (lf 7674692288364302270476) (lf 44535523156041) (lf 44535523156041)) (lf 2039929) (lf 1144052856904466556))) (node (node (node (lf 2483134469) (lf 138546786926620) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460773) (lf 1062972118612672548) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056403) (lf 8707610890496253411364) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 10671480971) (lf 1144001175226777630) (lf 10671480971) (lf 10671480971)) (node (lf 2072765) (lf 1153049062921994344) (lf 2072765) (lf 2072765)) (node (lf 16443547813) (lf 8707800042780114944038) (lf 16443547813) (lf 16443547813)) (lf 3490133)) (node (node (lf 10671579283) (lf 918833285130780716) (lf 10671579283) (lf 10671579283)) (node (lf 8560226109437932765320) (lf 8707908112678497615880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852679219) (lf 8560172059089269456956) (lf 7852679219) (lf 7852679219)) (lf 113262784528412)) (node (node (lf 10994466657705893576714) (lf 17046683744) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1990867) (lf 6936642382528994508814) (lf 1990867) (lf 1990867)) (lf 2056315) (lf 6715326495137909162008))) (node (node (node (lf 2617319431) (lf 819754091852234780) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220161190) (lf 1153044111294464038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353237) (lf 846766893926121508) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 10403094675) (lf 918821191845249054) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 6936615357632695353352) (lf 17114325151) (lf 17114325151)) (node (lf 66527500509225) (lf 8560136020396645777450) (lf 66527500509225) (lf 66527500509225)) (lf 3309929)) (node (node (lf 999903581552459918) (lf 100062001020974) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912724082885) (lf 6936714439023520940044) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104933028083) (lf 9445831947411052724284) (lf 139104933028083) (lf 139104933028083)) (lf 1116999920575774750)) (node (node (lf 34637770743847) (lf 1004407179635572744) (lf 34637770743847) (lf 34637770743847)) (node (lf 9002984002601856041108) (lf 7674692289463813898254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 114852675792889672658419804) (lf 810731499300421656))) (node (node (node (lf 110511187370119) (lf 954875276826345500) (lf 110511187370119) (lf 110511187370119)) (node (lf 11511308765289750364184) (lf 1071979318270083114) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990885) (lf 8707718976887310499876) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 117110136283269) (lf 6442811432) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377247941) (lf 6936723444023752441864) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040960235) (lf 8781496953679609561138) (lf 16040960235) (lf 16040960235)) (lf 3408249)) (node (node (lf 1351717) (lf 1116991671688233012) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 8560054939110678544396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9150688575524852891828) (lf 927853686511222860)) (node (node (lf 12282405043) (lf 1004417075508805644) (lf 12282405043) (lf 12282405043)) (node (lf 1630359) (lf 765693304271880212) (lf 1630359) (lf 1630359)) (lf 9335178535360133824700) (lf 112160387203096)))) (node (node (node (node (lf 1597575) (lf 1116979577059786780) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 1004393987374891044) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 8707800032884510294036) (lf 761931) (lf 761931)) (lf 17249067261)) (node (node (lf 9887652997285959254020) (lf 86867861372958) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1126003272882405530) (lf 1071972722408276028) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7315693605) (lf 1153012772662345766) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 3825410069) (lf 139646433230888) (lf 3825410069) (lf 3825410069)) (node (lf 44535120437257) (lf 8560136001704948105224) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554371817676) (lf 1098986069003108408) (lf 138554371817676) (lf 138554371817676)) (lf 107212584484888)) (node (node (lf 1035927981061849222) (lf 1135019264605683788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513254010252525640) (lf 9002857861673805905932) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 70926621024313) (lf 810731499300290584))) (node (node (node (lf 9463472261) (lf 112155286667292) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675319574692) (lf 1153037514090479652) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056347) (lf 6936741473815424745508) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 13892837519) (lf 7822230222052832739358) (lf 13892837519) (lf 13892837519)) (node (lf 34638307647519) (lf 1153052361456877678) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047274535) (lf 801734195918815274) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 1269899) (lf 13422362668) (lf 1269899) (lf 1269899)) (node (lf 5302231115) (lf 6936615359831718608908) (lf 5302231115) (lf 5302231115)) (node (lf 16846315699) (lf 8560226102284798001212) (lf 16846315699) (lf 16846315699)) (lf 136352529055772)) (node (node (lf 15771984011) (lf 139654620758136) (lf 15771984011) (lf 15771984011)) (node (lf 102762089264516544363790356) (lf 738668407972724750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980599019) (lf 9150296712871999160344))) (node (node (node (lf 11208351879) (lf 1135006070465789980) (lf 11208351879) (lf 11208351879)) (node (lf 31339772813353) (lf 950362886877184042) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 1062939679261130788) (lf 778319) (lf 778319)) (lf 3277089)) (node (node (lf 29139004497941) (lf 9298086841542593069086) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105533) (lf 7674512142180183867400) (lf 2105533) (lf 2105533)) (node (lf 13282196222757367775272) (lf 8707718980185845383210) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3244397)) (node (node (lf 6509813789) (lf 138546787385390) (lf 6509813789) (lf 6509813789)) (node (lf 121510062301381) (lf 8707601870102859120652) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104933028053) (lf 9445669822222513602628) (lf 139104933028053) (lf 139104933028053)) (lf 1335336)) (node (node (lf 61027123585067) (lf 1062972116733624328) (lf 61027123585067) (lf 61027123585067)) (node (lf 1777875) (lf 9445579720543152078862) (lf 1777875) (lf 1777875)) (lf 139105067245805) (lf 1134990677302935576))) (node (node (node (lf 900803497552822404) (lf 1135020364117164060) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819341467) (lf 116010422566962) (lf 12819341467) (lf 12819341467)) (node (lf 1990887) (lf 8707800041680603316260) (lf 1990887) (lf 1990887)) (lf 3162419)) (node (node (lf 954862087049461892) (lf 138546786975784) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7822338331541218279556) (lf 8781397851398063046664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 9003074055346641010738) (lf 16846282987) (lf 16846282987)) (lf 3539321)) (node (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465414) (lf 801717703244398604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523817079) (lf 1135023667417153620)) (node (node (lf 8929043885775664726162) (lf 1071979316256817164) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288981) (lf 6936777493816350752788) (lf 6510288981) (lf 6510288981)) (lf 115457138711704186634616894) (lf 10201333784))))) (node (node (node (node (node (lf 90119) (lf 138548666662936) (lf 90119) (lf 90119)) (node (lf 64325255864371) (lf 1004396184921784334) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967257) (lf 855765297222058004) (lf 8120967257) (lf 8120967257)) (lf 9445881521099734106334)) (node (node (lf 9597722763) (lf 139646433230876) (lf 9597722763) (lf 9597722763)) (node (lf 16845873323) (lf 122608297689144) (lf 16845873323) (lf 16845873323)) (node (lf 1925283) (lf 8781713118765142343716) (lf 1925283) (lf 1925283)) (lf 3522871)) (node (node (lf 10268893331) (lf 1144014369366392872) (lf 10268893331) (lf 10268893331)) (node (lf 13893181639) (lf 8560054936911655288840) (lf 13893181639) (lf 13893181639)) (node (lf 9224444023324234301610) (lf 936852081955274808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 1026919682161262724) (lf 918844281589432392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532717199) (lf 882782497342423052) (lf 131405532717199) (lf 131405532717199)) (lf 16712130791) (lf 138549404860512))) (node (node (node (lf 1597587) (lf 100059182333980) (lf 1597587) (lf 1597587)) (node (lf 93091568025196665124454420) (lf 116009483042852) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810635) (lf 6272640672762163413028) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 13758472325) (lf 86864505962526) (lf 13758472325) (lf 13758472325)) (node (lf 68723570810909) (lf 1062972120357503038) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 8707709970787567370278) (lf 16443580645) (lf 16443580645)) (lf 3359055)) (node (node (lf 84122707067016) (lf 1144050653250650152) (lf 84122707067016) (lf 84122707067016)) (node (lf 128107132035269) (lf 8560145008904202862600) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503516619794991923246) (lf 1153049056546455608) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116999920173121560)) (node (node (lf 57728185999399) (lf 136353267253326) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027448525) (lf 8707800028486463782924) (lf 14027448525) (lf 14027448525)) (lf 141303956283625) (lf 1116976278524887064))) (node (node (node (lf 11074117765) (lf 98959536537628) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796967) (lf 950362886608748582) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 8781415881189735350308) (lf 8389402717) (lf 8389402717)) (lf 3260687)) (node (node (lf 14026924169) (lf 7527091324072197799966) (lf 14026924169) (lf 14026924169)) (node (lf 1564831) (lf 6272523563778688778248) (lf 1564831) (lf 1564831)) (node (lf 15638257831) (lf 1044928579018096682) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 33537050976269) (lf 786476) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893197963) (lf 8559955859918876213260) (lf 13893197963) (lf 13893197963)) (node (lf 68727597867061) (lf 8781695117560772362300) (lf 68727597867061) (lf 68727597867061)) (lf 819744752982736926)) (node (node (lf 33538124898317) (lf 950349690455752712) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704738771093) (lf 9445480641351349747726) (lf 134704738771093) (lf 134704738771093)) (lf 2056435) (lf 810731499300388888))) (node (node (node (lf 9740061028098481635332) (lf 1116992771199516700) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279136281) (lf 950373881993625642) (lf 66524279136281) (lf 66524279136281)) (node (lf 8657838161) (lf 7674692301558441803812) (lf 8657838161) (lf 8657838161)) (lf 3309861)) (node (node (lf 83418980840614172431630340) (lf 1116979577060327454) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1663171) (lf 6936714436824497684488) (lf 1663171) (lf 1663171)) (node (lf 128108541542600) (lf 9445795908718429044778) (lf 128108541542600) (lf 128108541542600)) (lf 3482023)) (node (node (lf 319523) (lf 1144052852273938478) (lf 319523) (lf 319523)) (node (lf 130306960629957) (lf 7674593209172499939340) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664461525) (lf 9445795929609149972560) (lf 139104664461525) (lf 139104664461525)) (lf 107214464090164)) (node (node (lf 61027123585039) (lf 1004392886252634124) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728711) (lf 7010501419716539875348) (lf 1728711) (lf 1728711)) (lf 141304224653533) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 86864103194652) (lf 1138821) (lf 1138821)) (node (lf 64324987412517) (lf 1004407180038225934) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 7010609506107596963860) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 10403045515) (lf 1135043453861691420) (lf 10403045515) (lf 10403045515)) (node (lf 16845889707) (lf 134154579509304) (lf 16845889707) (lf 16845889707)) (node (lf 1876069) (lf 765703199876530214) (lf 1876069) (lf 1876069)) (lf 3178813)) (node (node (lf 10671546515) (lf 13690830888) (lf 10671546515) (lf 10671546515)) (node (lf 13893165191) (lf 1044909887320424456) (lf 13893165191) (lf 13893165191)) (node (lf 13429720636300764741676) (lf 1098981670956531768) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 1117002666804510792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 1152998479011184652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783975) (lf 16644595832))) (node (node (node (lf 1409359877) (lf 6442778652) (lf 1409359877) (lf 1409359877)) (node (lf 134702322573477) (lf 1004407181514620964) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 7231871364596804927524) (lf 2056415) (lf 2056415)) (lf 3318163)) (node (node (lf 9961448981879698046982) (lf 10603560990) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1423205656064065564) (lf 1153037517043269712) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 15906676933) (lf 8781505954281794551846) (lf 15906676933) (lf 15906676933)) (lf 3375445)) (node (node (lf 118757524684936) (lf 376876) (lf 118757524684936) (lf 118757524684936)) (node (lf 128107132035209) (lf 8781587002582412951560) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654017663182) (lf 8707718990081450033212) (lf 139654017663182) (lf 139654017663182)) (lf 98966985670684)) (node (node (lf 57727112224777) (lf 1135023662652194900) (lf 57727112224777) (lf 57727112224777)) (node (lf 696403) (lf 8781713105571002810380) (lf 696403) (lf 696403)) (lf 1121531563521933528) (lf 711652306961285144))) (node (node (node (lf 13221798021) (lf 376860) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407757334) (lf 1062972118746890278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241755165) (lf 8781451909986754379812) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 1712265) (lf 9297978755151535980574) (lf 1712265) (lf 1712265)) (node (lf 17114325151) (lf 8559919828922833928200) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 7010609518202224869418) (lf 15503777959) (lf 15503777959)) (lf 3211625)) (node (node (lf 87421577519247) (lf 1144050653250650156) (lf 87421577519247) (lf 87421577519247)) (node (lf 44535388872717) (lf 6272631652368769122316) (lf 44535388872717) (lf 44535388872717)) (node (lf 112434528969722038816768052) (lf 9003074060844199149628) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107212987695134)) (node (node (lf 59927477723173) (lf 1004396184519131144) (lf 59927477723173) (lf 59927477723173)) (node (lf 9003002018649834406084) (lf 1152999578522812430) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 70926889558077) (lf 10200875032))) (node (node (node (lf 9740205152083657170950) (lf 13422362652) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 66524279021593) (lf 1062965521945559082) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 9002857874867945439268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 99516071190661) (lf 138549069316126) (lf 99516071190661) (lf 99516071190661)) (node (lf 97926681115943859833552900) (lf 8707601867903835865096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 1098976173398360114) (lf 7449976939) (lf 7449976939)) (lf 3277173)) (node (node (lf 1368227) (lf 113261777895476) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 6936741460621285212172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298276040563618513108) (lf 9445831974898843418734) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 918844288233209928)) (node (node (lf 11289650596080848748562) (lf 950362884863918092) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2023647) (lf 6936723450620822208532) (lf 2023647) (lf 2023647)) (lf 9445872513900345131196) (lf 9371765728147973521432)))) (node (node (node (node (lf 1138823) (lf 927828389891653660) (lf 1138823) (lf 1138823)) (node (lf 64325524332597) (lf 1153044109683851278) (lf 64325524332597) (lf 64325524332597)) (node (lf 14564270233) (lf 9445579723841686962196) (lf 14564270233) (lf 14564270233)) (lf 70927023808609)) (node (node (lf 13624500363) (lf 86864505929758) (lf 13624500363) (lf 13624500363)) (node (lf 1126004373065187498) (lf 1004417078730031164) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258149) (lf 855775192826708006) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 12282159239) (lf 786472) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874311) (lf 7010609499510527197192) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135037413930598604) (lf 1098982770468175928) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473791)) (node (node (lf 126456052375714) (lf 113263388508236) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750412365) (lf 8560136003903971360780) (lf 53331750412365) (lf 53331750412365)) (lf 70926621122665) (lf 83565568294936))) (node (node (node (lf 4630618117) (lf 139646432772124) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460757) (lf 1071979317867429924) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728667) (lf 9445480653445977653284) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 13892706443) (lf 86867861422110) (lf 13892706443) (lf 13892706443)) (node (lf 16980091061) (lf 1071986468652433516) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 8707908129171172032550) (lf 15369543845) (lf 15369543845)) (lf 3539285)) (node (node (lf 10671579275) (lf 100062001020972) (lf 10671579275) (lf 10671579275)) (node (lf 8560262138234951729288) (lf 8781695088973470040072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577896691) (lf 8707746011679214305340) (lf 16577896691) (lf 16577896691)) (lf 13087014940)) (node (node (lf 90068884478223274941366282) (lf 1135043453861691488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 9002677718788222386190) (lf 1728659) (lf 1728659)) (lf 8523849851) (lf 7526983234382605828120))) (node (node (node (lf 2617368583) (lf 98962489376796) (lf 2617368583) (lf 2617368583)) (node (lf 1107989974220161174) (lf 950357389318963242) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353229) (lf 855774093315080228) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 12013707411) (lf 112160789856286) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833759) (lf 7674485120582419595272) (lf 140200551833759) (lf 140200551833759)) (node (lf 13282196222757368004680) (lf 8707709972986590625834) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342697)) (node (node (lf 999903581552427150) (lf 13690830894) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 130306155323595) (lf 7010501415318493364236) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664576213) (lf 9445777905315035807806) (lf 139104664576213) (lf 139104664576213)) (lf 1134996726899245086)) (node (node (lf 25841409253391) (lf 950373879711924232) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 8560136005003482988558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852675792889672658288700) (lf 819738698689380376))) (node (node (node (lf 10268778629) (lf 13690830876) (lf 10268778629) (lf 10268778629)) (node (lf 11511308765289616048152) (lf 1098994318964588586) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876163) (lf 9002866882067200196644) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 810731505810817156) (lf 100059182383144) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846266603) (lf 9002857882564526833714) (lf 16846266603) (lf 16846266603)) (lf 3424633)) (node (node (lf 29140078370853) (lf 1135006070466150452) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898083468) (lf 8707628891700623392780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298262528114529304756) (lf 112163273048140)) (node (node (lf 12148170899) (lf 1044951121422778380) (lf 12148170899) (lf 12148170899)) (node (lf 2023575) (lf 6936741465019331723284) (lf 2023575) (lf 2023575)) (lf 9445872510601273245884) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 1134993975837704220) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 950352990869733412) (lf 33538661720085) (lf 33538661720085)) (node (lf 1007709) (lf 9445777882225291624468) (lf 1007709) (lf 1007709)) (lf 17249067257)) (node (node (lf 9887797112474035109892) (lf 10603528222) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1126004372394033306) (lf 1071979319478042684) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7852564549) (lf 7010609516003201613862) (lf 7852564549) (lf 7852564549)) (lf 3227973)) (node (node (lf 31337759285257) (lf 16643981352) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259970569) (lf 8707709954294892953608) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598604) (lf 1153029265336860728) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 107212584632344)) (node (node (lf 31338833174565) (lf 136353133035596) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513262256791076940) (lf 9445579719443640451084) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 113643749955258445950943320) (lf 819738698689249304))) (node (node (node (lf 10000343173) (lf 6442811420) (lf 10000343173) (lf 10000343173)) (node (lf 1098981675319574676) (lf 1153044111160246308) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 7010528450110397169700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 927828394254614662) (lf 810734800788160542) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823216672815) (lf 1153055659991761012) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449927719) (lf 6936777505910978658346) (lf 7449927719) (lf 7449927719)) (lf 3375457)) (node (node (lf 1946329101) (lf 13690830892) (lf 1946329101) (lf 1946329101)) (node (lf 13893214411) (lf 6124985642184786214924) (lf 13893214411) (lf 13893214411)) (node (lf 9224480056519836713138) (lf 8707800054874742849596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138551552344092)) (node (node (lf 128654337392778) (lf 139654889193596) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762974726248130400632852) (lf 6936714440123032567822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072827) (lf 9297870665461944008728))) (node (node (node (lf 11208417415) (lf 1144013269854748700) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813337) (lf 1004406082405629994) (lf 31339772813337) (lf 31339772813337)) (node (lf 1040479) (lf 1071946878650089508) (lf 1040479) (lf 1040479)) (lf 3178789)) (node (node (lf 46731190542357) (lf 116558836432926) (lf 46731190542357) (lf 46731190542357)) (node (lf 17181425852) (lf 8707529810309797806088) (lf 17181425852) (lf 17181425852)) (node (lf 13282196222757233557544) (lf 9445588743135569625130) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3309933)) (node (node (lf 6509813785) (lf 16643981358) (lf 6509813785) (lf 6509813785)) (node (lf 130306155323589) (lf 8781388846397831544844) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104933028021) (lf 9445795923012080205892) (lf 139104933028021) (lf 139104933028021)) (lf 13087014958)) (node (node (lf 61026049810447) (lf 1071979315988381704) (lf 61026049810447) (lf 61026049810447)) (node (lf 1827033) (lf 6272631656766815633428) (lf 1827033) (lf 1827033)) (lf 139105067180221) (lf 1143997876691894296))) (node (node (node (lf 1138699) (lf 14227767324) (lf 1138699) (lf 1138699)) (node (lf 12685041835) (lf 122607492333618) (lf 12685041835) (lf 12685041835)) (node (lf 1892547) (lf 9445669804630327558180) (lf 1892547) (lf 1892547)) (lf 3227955)) (node (node (lf 954862087250813060) (lf 139646432821288) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412634141899923931268) (lf 9445480638052814864392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 9445795913116475555890) (lf 16040943819) (lf 16040943819)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 918834385984782390) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100948774286038799349235726) (lf 6936777489418304241676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121147447) (lf 1335392)) (node (node (lf 1482805) (lf 1153044109549633548) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 8707664924895688933396) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186097745982) (lf 1116976278525444120))))) (node (node (node (node (node (lf 155655) (lf 139648178307096) (lf 155655) (lf 155655)) (node (lf 33538661834789) (lf 122605076414478) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901705) (lf 1062930883168108564) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230)) (node (node (lf 10403029131) (lf 16643981340) (lf 10403029131) (lf 10403029131)) (node (lf 12819259563) (lf 127558314950712) (lf 12819259563) (lf 12819259563)) (node (lf 1990851) (lf 9003074047650059616292) (lf 1990851) (lf 1990851)) (lf 3211577)) (node (node (lf 10671562903) (lf 109957605818408) (lf 10671562903) (lf 10671562903)) (node (lf 15503794375) (lf 7674647250169005228040) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 1044938474622779448) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 1026919682161262724) (lf 112163608428616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781650092566125297862) (lf 1044912086343680012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130743) (lf 138551552344160))) (node (node (node (lf 7158066364012550996100) (lf 109955994943516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996995749) (lf 122606552809508) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056413) (lf 747687701855387684) (lf 2056413) (lf 2056413)) (lf 3252619)) (node (node (lf 112159649513604) (lf 810734797835304990) (lf 112159649513604) (lf 112159649513604)) (node (lf 68723570745373) (lf 1071979319612260414) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241477) (lf 8781496947082539794470) (lf 15638241477) (lf 15638241477)) (lf 3457359)) (node (node (lf 972861642219094152) (lf 1144052852273938472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 114912455598217) (lf 7674728314962298044424) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983758) (lf 1099008059235991608) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 10939105308)) (node (node (lf 57727112241161) (lf 138552290541646) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448521) (lf 9445669791436188024844) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812360920) (lf 1134990677302804504))) (node (node (node (lf 13221601413) (lf 100059182383132) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930791) (lf 1004406082137194534) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321693) (lf 9445498667844487168036) (lf 6510321693) (lf 6510321693)) (lf 3293455)) (node (node (lf 1712271) (lf 819742000042917918) (lf 1712271) (lf 1712271)) (node (lf 2089151) (lf 630578718380752904) (lf 2089151) (lf 2089151)) (node (lf 16040911047) (lf 1062942977796014122) (lf 16040911047) (lf 16040911047)) (lf 3195235)) (node (node (lf 85837127663780156267462668) (lf 138546787385388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8634004080183119200394) (lf 8781316788803793485836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528305913909) (lf 9003056046445689634876) (lf 66528305913909) (lf 66528305913909)) (lf 878301993499017246)) (node (node (lf 59927477723179) (lf 1004392885984198664) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330671253) (lf 765690005736996878) (lf 121510330671253) (lf 121510330671253)) (lf 2056427) (lf 927825091356852248))) (node (node (node (lf 9740205143286557491204) (lf 1135007169977434140) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638497305) (lf 1004417077522071594) (lf 31339638497305) (lf 31339638497305)) (node (lf 106390194929471084095537232) (lf 8560136017098110894116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326245)) (node (node (lf 99516071190675) (lf 1134993975838244894) (lf 99516071190675) (lf 99516071190675)) (node (lf 1613893) (lf 7010501413119470108680) (lf 1613893) (lf 1613893)) (node (lf 136355080093896) (lf 846774590507515954) (lf 136355080093896) (lf 136355080093896)) (lf 3178869)) (node (node (lf 352291) (lf 819754094670823476) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 8560036924712169029644) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 9445795942803289505896) (lf 139104664461493) (lf 139104664461493)) (lf 1135014320561684532)) (node (node (lf 1466419) (lf 950352989259120652) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 8781388850795878055956) (lf 2023635) (lf 2023635)) (lf 139104664527069) (lf 819738701508034584)))) (node (node (node (node (lf 1204357) (lf 86864371630108) (lf 1204357) (lf 1204357)) (node (lf 64324987412501) (lf 1004417075643023374) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885013) (lf 8560136008302017871892) (lf 16711885013) (lf 16711885013)) (lf 2105473)) (node (node (lf 11476787339) (lf 1144050653250650140) (lf 11476787339) (lf 11476787339)) (node (lf 12013887643) (lf 134155384815672) (lf 12013887643) (lf 12013887643)) (node (lf 7315726437) (lf 6936741474914936373286) (lf 7315726437) (lf 7315726437)) (lf 3195197)) (node (node (lf 12282159251) (lf 13825065000) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 1062924286098341896) (lf 1646665) (lf 1646665)) (node (lf 110016824868412175078228012) (lf 1153024867290284088) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 1135017065582428232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 7010609501709550452748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783927) (lf 16913031292))) (node (node (node (lf 2483101701) (lf 327708) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573461) (lf 1044951123033391140) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 7674593222366639472676) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 9961593097067773902854) (lf 1116979577059901470) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11658900734476825231388) (lf 1153044114113036368) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 15906676901) (lf 9445588740936546369574) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 118757524668552) (lf 138546786975788) (lf 118757524668552) (lf 118757524668552)) (node (lf 8560262142083443769540) (lf 9002947931467330224136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139654017630414) (lf 9445588753031174275132) (lf 139654017630414) (lf 139654017630414)) (lf 100066497314844)) (node (node (lf 57728185999369) (lf 16643981408) (lf 57728185999369) (lf 57728185999369)) (node (lf 1745107) (lf 9445795892225754628108) (lf 1745107) (lf 1745107)) (lf 1153058410315186392) (lf 711652307095502872))) (node (node (node (lf 1105927) (lf 136347495284764) (lf 1105927) (lf 1105927)) (node (lf 105015642841255) (lf 1071979318001647654) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369885) (lf 9002812838871671652388) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 114358739894408) (lf 900806793335734302) (lf 114358739894408) (lf 114358739894408)) (node (lf 12819292319) (lf 8707493781512778776584) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 7231970447087142141994) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3228009)) (node (node (lf 999886538786652302) (lf 1144052852273938476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 59928820162573) (lf 6567779557548658819084) (lf 59928820162573) (lf 59928820162573)) (node (lf 112434676543674628493180980) (lf 9445795918614033694780) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 10940039198)) (node (node (lf 59926403915789) (lf 122604673761288) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 7010609502809062080526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 70926889492541) (lf 1116976278524985368))) (node (node (node (lf 9740205152083657170948) (lf 1117002666804314140) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11511025036863824265240) (lf 1062972119015325738) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892581) (lf 9445579732637779984420) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 117108257235077) (lf 139648580960286) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747322053) (lf 8781388844198808289288) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315742763) (lf 1153019369732112434) (lf 7315742763) (lf 7315742763)) (lf 3252619)) (node (node (lf 1400995) (lf 954862083492184116) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 7010528436916257636364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298276040563618513076) (lf 927851487487967304)) (node (node (lf 11289920813158069854242) (lf 1004406080392364044) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1826967) (lf 9002758786880050085908) (lf 1826967) (lf 1826967)) (lf 9445872513900345000124) (lf 900803494800850968)))) (node (node (node (node (lf 1204359) (lf 86867861291036) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 950352989795991572) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 8781505944386189901844) (lf 16711884953) (lf 16711884953)) (lf 70926889590881)) (node (node (lf 7453250302387237781643) (lf 810734797835272222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1126004373065187482) (lf 1044957721713770556) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 7852630117) (lf 1044926379994841126) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 1253401) (lf 136347495694376) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 7231970428395444469768) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554371817700) (lf 1153025966801928248) (lf 138554371817700) (lf 138554371817700)) (lf 3506559)) (node (node (lf 126455045701766) (lf 13690994764) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750412361) (lf 8707709956493916209164) (lf 53331750412361) (lf 53331750412361)) (lf 70926621122617) (lf 83565836730392))) (node (node (node (lf 4630683653) (lf 3087368220) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 1098994318561935396) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 6567806592340562624548) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 10671480967) (lf 10603577374) (lf 10671480967) (lf 10671480967)) (node (lf 16980091061) (lf 1099008066416705644) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 8781695105466144456742) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 1302683) (lf 12214255660) (lf 1302683) (lf 1302683)) (node (lf 8560262142083443769480) (lf 9445777875628221857800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662515) (lf 8781532987974186729532) (lf 16443662515) (lf 16443662515)) (lf 1335324)) (node (node (lf 10994736873683535806474) (lf 1144052852273938528) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1744981) (lf 6125057700878335901710) (lf 1744981) (lf 1744981)) (lf 17114833147) (lf 711652310450946072))) (node (node (node (lf 9597689991) (lf 12080021532) (lf 9597689991) (lf 9597689991)) (node (lf 1107986125593821334) (lf 116009885696042) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138553297895628) (lf 936838887815708708) (lf 138553297895628) (lf 138553297895628)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 927828391100006430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 6272559592575707807752) (lf 1564861) (lf 1564861)) (node (lf 13282196222757368004648) (lf 8781496949281563050026) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178861)) (node (node (lf 8191210140077751713934) (lf 13825065006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130305886871749) (lf 7674584201973245181964) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664576181) (lf 9445795919713545322558) (lf 139104664576181) (lf 139104664576181)) (lf 1135014319085289502)) (node (node (lf 61026049810471) (lf 1004417075240370184) (lf 61026049810471) (lf 61026049810471)) (node (lf 778329) (lf 8707709957593427836942) (lf 778329) (lf 778329)) (lf 114852675792889672121417788) (lf 83569326522392))) (node (node (node (lf 13490004101) (lf 13825064988) (lf 13490004101) (lf 13490004101)) (node (lf 12819341491) (lf 1153037514493132842) (lf 12819341491) (lf 12819341491)) (node (lf 1876131) (lf 9445588739837034741796) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 954846693886673028) (lf 6442827816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182341) (lf 8560036922513145774088) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726091) (lf 9445579740334361378866) (lf 15906726091) (lf 15906726091)) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695823) (lf 8781415867995595816972) (lf 1695823) (lf 1695823)) (lf 9298276040562678857908) (lf 113262784675918)) (node (node (lf 12282388627) (lf 1044957718492545036) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002143725928598) (lf 9002776801278559600660) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087) (lf 116558433779736)))) (node (node (node (node (lf 1335435) (lf 2953117724) (lf 1335435) (lf 1335435)) (node (lf 64325524299813) (lf 1004396186398179364) (lf 64325524299813) (lf 64325524299813)) (node (lf 1007691) (lf 9003074038853966594068) (lf 1007691) (lf 1007691)) (lf 17249050873)) (node (node (lf 81000834017453136196747268) (lf 1116979577059868702) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548349) (lf 1099000917242314812) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 7231970444888118886438) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 3825410057) (lf 16912449576) (lf 3825410057) (lf 3825410057)) (node (lf 57729796874249) (lf 8781496930589865377800) (lf 57729796874249) (lf 57729796874249)) (node (lf 138554371768524) (lf 1062963868517138488) (lf 138554371768524) (lf 138554371768524)) (lf 927848735823216664)) (node (node (lf 22542605918217) (lf 138552156323916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513262256791076936) (lf 8707718963693170966540) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 113643749955258445950812216) (lf 918817891967795224))) (node (node (node (lf 11074084997) (lf 360476) (lf 11074084997) (lf 11074084997)) (node (lf 1098981675319459988) (lf 950352991003951142) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 7674611236765148987428) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 1171597) (lf 98966650126366) (lf 1171597) (lf 1171597)) (node (lf 69823216672799) (lf 5460866824533992112136) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040927463) (lf 9002812842170206535722) (lf 16040927463) (lf 16040927463)) (lf 3408225)) (node (node (lf 4093878293) (lf 113256140750892) (lf 4093878293) (lf 4093878293)) (node (lf 15772262603) (lf 6567707499954620760076) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 8781587031169715273788) (lf 2007157) (lf 2007157)) (lf 107212987285534)) (node (node (lf 33538124898341) (lf 1004379691844468744) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974708232082422267924) (lf 8560027918612425900046) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114816755) (lf 9371657641756916432920))) (node (node (node (lf 13356032135) (lf 954863182198259740) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 950363986388828202) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 1098968476816965668) (lf 1827023) (lf 1827023)) (lf 3195173)) (node (node (lf 46732801155093) (lf 9150539910550412492830) (lf 46732801155093) (lf 46732801155093)) (node (lf 565315) (lf 6125057697579801018376) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 8707908131370195288106) (lf 136904835915977) (lf 136904835915977)) (lf 3162479)) (node (node (lf 6509797401) (lf 16912449582) (lf 6509797401) (lf 6509797401)) (node (lf 114912724033677) (lf 9445471633052583362572) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905641205973) (lf 9445831951809099235396) (lf 136905641205973) (lf 136905641205973)) (lf 1597486)) (node (node (lf 34637770711055) (lf 1153044109281198088) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777863) (lf 6567779561946705330196) (lf 1777863) (lf 1777863)) (lf 141304224719085) (lf 83569326538776))) (node (node (node (lf 1006739467) (lf 786460) (lf 1006739467) (lf 1006739467)) (node (lf 12685041819) (lf 1098994319501459506) (lf 12685041819) (lf 12685041819)) (node (lf 1892515) (lf 8707908128071660404772) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 1237015) (lf 98962489376808) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 765686707202113544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 9445831941913494585394) (lf 16040943787) (lf 16040943787)) (lf 3219847)) (node (node (lf 98967120789636) (lf 12214599734) (lf 98967120789636) (lf 98967120789636)) (node (lf 100949364644900102929465358) (lf 9002812825677532119052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800631) (lf 1597536)) (node (node (lf 33538930286643) (lf 1004392886386851854) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120901717) (lf 9002812830075578630164) (lf 8120901717) (lf 8120901717)) (lf 141304358985967) (lf 1134990677303361560))))))
set_option maxRecDepth 524288 in
private def p22016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64624580270322122c0138591022a09620dbc16b096614dc0c3800f03f505a62f185a50add001e00381fd03d90396335808b8dfe19d2003c00704862c0c0458b2302d60ab40c1800b032e132459684f10326093c583804515960204120816903da364c593849715b603940f082330cfa2c6431381c50cee06da045c00702d2022c0f642ad800e11bc0b581950482125c56d84b3165e001c6c984a906660ce45858b290b3212340b481ed01162c8c12784ea848705ac113818308de11c46d0416983da05ac0b3816916062c1c113818308de07cc0ca4227801600340cb8479037907b66c98b2702d606046ca817e8117125c56d8d93164e07b459783b9093a2c2c0b58243008a060c25484af16522cac2cc82ad01162c6411384eb960e14cc0f0854d0cf61bf4373408b95b60ee424e8b0b0ba2154437486250d0e022c13942ad88de001c0b58da68487125c0038d93161605ac156824104862c1c1138b19107612bc0c1800b03250ab6565849715b6001c6c98b2703da2cbc1dc849d161603941138b1910760514257851f055a1a4431386eb0aa2164c2cc8b2903e3131427140e595b62cbc1dc8037160e03440f0867b0c46192c07241ed892e2b6c585816b0966060c0c0800d008a08b41198acb160e2c640a280d1048607b433d86230d1a0aa40e881c516562c0c0d9c4f90379001e0b58007165e12cc0d98b19046606020f0c0d103d906ce57a81f103662c0c24b8adb09d62b2c0a281e1000e2cbc259850f82d600340c141e182d62c8c0f081bd09f22cac0e8883683c307840ef8ad489d7001c59782af896609c60b582ae836707c45918af5000e2cbc2598165092e2b6c0b581d309d6051404081c5055206cc339868c83e3001c59781f104e22c64259816b03062cac022804d15962c9c1ba835103a224f2138cb2b096605ac1198187008a01345658b2706ea0d4449981c904f22c0a0f8c1f105ae2c620f8c007165e12cc0b589d513ae07c41388b03038a13ae56582af808a060a138c4f90a2e06f42f385db05162ce20f8c007165e2bd424b8b0b011604943e9822d160e091416187d4800f2bd424b8adb161605ac0f88b07000e091c5918277163209c459484a91b26060c5938029008a0ee4565814505b20aba138c1f1160e2c2c1238b2304ee2c6413885cd05b22cc2138cb0b0b3212440d284bb04e2135a235c2e1009a12d417e4339876e0ee459382e1009a12d417f4271961616642488247164607c4583849715b605ac36686250d1e1b6437485510a960edc1dc846b164e0b8402684b50602061c1a48227163209c4595850f038e0a1c581427196320d9c56581450559001e57a849715b62c2c6c98b27093a00dc1dc84eb1652166425d81a51b4a2c2c0d281650672001c13840e581160392138cadb161609c4045868b01ca18b4327451f892e2b6c5658145095e2c9c1dc849d0a7e27542e485cd166218a428f8b03069202040e28d9889d7125c56d8d93164e0ee401b849d03e22c1c29f816b13aa12a40c18181008a089c5658b19028a0abc41d862909d62c0c2e48081038a147c1a48d9890772b2c56d814510762c9a275cd93164e125c56d8037077212a40f88b0702d606041138183008a2b2c58c8145055e127429f816513aa18a45818081038a36641a4851908f213ac27984e3165a164c0eb8551036a1b9c339c6fd0ce518a627c85170bca07cc1ea885e855f2c6424e82df16162cc42e685970aa21bac37686270c521a4434f82af05da07440e2834916562c0c6d1c4f90a3120ee595837506a2074441d41f182ca125c56d8b0b01a214cc12281f10cf6188c34c86e71b262c9c16f849d006e0ee42a682eb0b26166418784e71651125e0b58049092e2cac2578182892f0124585816b1b3e07f4118822b046e2c645838b2f0ba205a42998497030611bc2548b290b32152c37386230cd219ec6d18af503de369e12081949b4705a40d282451b45369633486230d96135a6d1c339000e07c26d0c197002a06f26cfc0491b3b05ac0bf4d9b87c609621bac375084a0dba320c6bb0c81366601a82df045608b456d8b2f028a0ee404f82ed1b2f18fc34ec6ef0d3936560248adb008a2b2c014800d05be05ac238848d095e12cc5958b2f06a20ee417686990c4619cc0de8b0302ce13bc04081c9036d364e0b5804d096a060a6c8c6db0cc31bbc3304ad595aa2cb404784ff0379146e28d84710a3d17762ee85169abf059c02a81d50319346e21c836c96232c4418e8d1b0b36357a6c6c5951b19363e02984bb031936362e589b893230c7c4c84b39812a10f2588cb39162616545884b398b36166459c4d7b87ba0f6c0468091087913a6468889d09a623aa273c4e908de139a194c45f1af50c86194832107ed362e27f852a8a0314040de4d898b8e17142454d87826a009a19cc4bb031d0cce19c83df0665361617083cb09620c026c1c4fd09f610f26c0c4150259137635f84db8e0a1aba234c4dd08d2136a6bfc6b10dee19526bec45f060a0cf41d183889af70c141c64d798b861822297c5bd0be514b629784790a590a5620b812c825f140c21e4125825e0f8c0924293852a10ec1494d77830600340de4d75897213c42924d738a22144c2454419826e05421ebc3ad07ae10641de408b95b6046c5854087810e022c21e4d7181aa07ea6b7c16302f5) (ReplayFast.packedGroup 6 0x11742fd45fd88ba17f22fcc45d0bf10e0622d838086f7116c1bd437f88b60dfa0bec16302f905de0b181768c6b1bbc31a46b98dfe1ae234dc6ff0d35197e37f865e8dab1bfc36c43d98dee0f62364c6f70de919fe37b867e8d2b1a5437146bb8d2a1b52355c6950d551a8e34a86a28c8f1aec32346378d7618da344c6e10d111936370864c8d8f1bf436f46438dfa190a236c6c908d91ae6363846c87b31ae41ec4e158976063e0b2818e82d312940b443cd881a11441e64dfd820e0542581c461160535e620b8dfc8dcf059c373469f82de1a7a24bc16d092d06de11681b68a0305bc2804ae988c235e20c2c16b03090be617082f885ff0b8417f453d876614f206bc3b501ad06060b58180830705ac0c1419b82da066a0cbc16d032d06560b68194832705b40c943d5875e0f521e7c3af079d0f4e1d783d2868f0b941a342fb85c20bea17ec2e105f90e2622f8388837b05bc0de438b88be0e2a1c3c45f070d0e3622f838c871f117c1c7460d88c21832302c4610c0918262308608800f001c57441fb82e207ea6b8c1711ae10a56085829482ab118c0aa414f88c6053a0a8c46302a1181e23086068c1711843054705859e1c126e8c2cb1ba11b3e0b686ce82af118c0ab4e13867a0dc20a9c46302a5374e6e9859e9c230ea41984e0f88f6138a706c4450b6a15ec7014b038b1a2c0a705c3f50251382610d822318a51c26094812d01d2375209ac463026917562a483ad089e0a942ea46b38d661c22595c4a909c917562ea80e1165502de20585431bb6375c2d040b3816602dc0134ddb8816113c6ed4e0787e60cda701c4050c2e380a702c57b0c2216d422782a50a8a380e38185d49b7f03c46f1470f82d636fa2ddc5bb0b72122a1b5c3a506d51a5e214843b0be5196634b86588e1b1c3c22e870d0bf538062c38dff8aba16aa6fec5870b5d37ee2ae85a89bf3098c6fbc57d0b450f4620883d09beb0294013493b89a624ea57dc04901ed18ae11d8afb0479002600486bb0c550f462b483d0926711844994df3835e2bc257dc04903051b161f981268d671b143594aef966a2bbc0d08afa8d4b1c3c3524df18b7a0ad42ae85ee9bdf16f415a8af4836705bc0d94ded857a09326f5c3ad07fe03842a3844b07790f361d783cc93af0ebc4eb4de987c60fd42d545eb88aa17aa311c3af08a615a43114ad588c62b5220cc4630831379e652834f16c50f461d7845307a109360c5824c8e07167c129c2530e0537966eb859e9bb70eb406e8dda81d703cc07580268e0b118c089813702ad094e38286f284a309441fa82528caf195c36287089ba3163c6e84de38216378620881289ba3118430d8dd09bbf109c21482969bbb0eb46edc543077924ce16889329bb301e46c04dd789b61bca6eac07500e2009a593c463164d2cc62da8b308d031c3c340462d8c5a1a026e9cda10de11ade38786b707b11b962c4858d09151a9e37286a69ba316dc3034dcf8ad2114c2f74dcd820e0eea6e5c46305a610621e8c0f107a137261d9843c9b8f13142724dc5810e009a6e1c5870b55170615985c09b7f12a40c043bb88c636fa1b7c3ad07f6119c1dd839105ce0dba6e0c3ed07ea36fe16284189b7b10ec2f746838dee1a0a6ddc5850b02122a2e0c5bd0bdd16fe2e085bf091536e602180f5003a029a6dbc4610b860b4c3064db5875e11441e84db3875e0f421e6c2ef079936c61d2833d06d936be25185169b5b0ebc1e646c38d8a1b0a6d5c4f30fa536a625f8da789461392585c1f305252bd60f9829691e7105c094489388c60b240898150903f105c57a4135826a02cc0a746858d2e1a123e0c7c1103d1abe58586ae8f8323cc3e088929b431c3c3864d998b0e044c6cac1f304a9361609b846308320a5c086811303f51f0647982c508c62b543e0815f103d2cc622e857f057e17ea597c305066d2cb6382870296571c1c59583bc8d631ac42ea86f70e0d224e0ad889296571bdc3584b27859e044c20c4b238e062c2e3828710960f170c2c184610c3a0b1c3034b03897e181257ac10b025115662a9855909151be636186c50df12b6e2da85d495ab041c20c4acb881e16aa0bdc03902f5275e22882ef079d19a603486690dfa18c24eac4cd09960fda49ec4ff0a5124ce2e1858f0c0d06660b684cd0331217e242847900b2065a41dc4a309c51f4e25185188ddb104c1fb46eb882e04aa0f8c4a303e11ba6258856e8557174415546e789e2077404181b48d9f131424b46938dc21a4a350c4bf0a511a7e04781bc8d23012c07d468f8d761a82346c3390cb91a2e0a0809a8d0f0d641b4843c8cfb068457a467b90261e6c0ae88548ceb0c24013466d8102027a175c2df07720baa1e3c3c701f5196e25284e48ca7012c1e580fa8333017c0cc45b1809636122d4c5a907c216c2327c6ef0d9d192e09d8139004d18f637f863c8c5f11542f7462d8e1e1bc2314c2cb0a51189e09c829683df059412281ee8c4b12bc28b430185c20d9c180418782d6012411881868c4710341e845f586ca0d5c21e45ed8dfa19ea2f1c62f0ca5169621b83708a9f17b421385f485530504154454d85c20c022a5c4bf09c9147e25f84e285db0b7c176854f09d71a7c37086ec82ff05ac022817e892f016c0cb43398dfa19a2156c16b009a12d40c2424f8c4e19b20f6c6e10cb5078627a84f70879)) (q (ReplayFast.packedGroup 6 0x1540f18ec69d9b05744254ecb88be11842964ec9823e0192763c4bd03193b1630a89b09d87117c23084ff099214c2760c4d91d7f1aec3384ebd9232056c4504ebb82521eae3d58ebd1d7620b23d5c4630f56203275ec1591d791eae231889b02be1eaa75ec15b0f953aee0ae87949d73132424b4eb7806605da75ac45f08c6023c02d80bc9d67105c2d742138426085c6364b2582b622b2573cae7035606a45924ae798e206bc5734eb1806a0ba46cb809c9d5f00bc6b74ead80be016c1c44eab89f21a7a754c49b1d4a36466c8850c9d4f13cc26483830a553a960198d6e9bff187c6ff45fd8a4617f21bec303072e0df2750c53703f526567508987072e2652751c84102be1f6a750c3950732262274fc40f08a6156c6d64e038c22380a711c4551c4539b619584a700820bfa2d3c4a30956169a201c403072e119a046c0d3011a009a65ec403088a119a64bc05b1d05049e208807501de049a0f7c53303dd0bf602084a706560bf264ac4f9095e1462621c045014d30fe0c582bd19291eee3dd8c37986e05740ad87a28f7f057c3df4c379032206e0af87b88f77238c43f81590ff51e963d288e51cda22023d2c7a51036057c3dd4b0d84ba260257bcaf718b230c40d18aea95ef2c340ce81a915ed2c36586819f192d24d625684b10a9d20e627f8e588fab20e449a815f0fa924ee3e0893b12912df601e807a96d30e242954b4f969e2df465e81cb16d12df60df81c116f92d3e61b8c4b038a2d3a3d7c14b116a1ebc0af881097ff2ffc63281c117252ffe0e281bf16ad2dc66688b71039630fa5bac14b09d12db65ba8bff16da070c5a94bff83922ffa5bacb9718d2070466a4b5b96b607140e58c4296b72dd40df8b5a9d3b02fc06583889d3733840df8c829d33008400980a69a5b34b474c8cdb038a2e7a74cc1c703a22dba696cd2d199a07245c74e978f9a057444e47ed895e1fb40c14e95895e060a749cb810b362e72748c4b30301397672e84e29d1f186c746c2b305b92ffe0e78c3a8f4b056c0ae87a497f3056c4314837803a03ea3e8c92b106e057c3e84bdf97f22ffc627821b17bd2ffe10c821717fd2fe66768bf904463122745c4af03013a2602180fa8fdb004400986e4828f113404c8146862717dc3f683129c4304dc14b82931c42054a743c6090c1616342df4e85809201341e74e8383361634264860c9d0312ac2b74e7f9b5a36cc02580f49cfb109c21482989cf70d1401349d7881a275a73cc40d066d39de0218047079d02ce08680b29c5f0a647178292816702cc6c3c10d02aa054c0888d869ceb01147334e73858a04dc14b4e71826e054a737c3e307e60cd2727c30d01720e22099c4810ae50436099810d02a1305e29882bd0a46305a129c50904a5176672782e88b3f04341dd42538b3e094c2ec4e6d82b21ff25dac4d900d225be31b86d286ff170c6e0860686770cec1bf486983f60a5a3f5c13903f51bee0708bb502963062379c57d0af621a205bc57d016d1ade24085188d5b198431f46518a12175a2d0c5450a8625ba1ebc049062f12cc0c24311875a0c4435686b509b61adc2f186f302420c5c2d043bf80961532189c57f0fd50c461d683d7077e0c4c09086510bc61adc37d831086270c4c18e86b70de21682735c4c309820fda734c80702ba23ba72ec4a51cb903f607e84669ccf12bc0c24e6592e218544bd4e638882379255ecab90ba22af2359c6b315b5374e2a285b51ba617ea37cc59f0df2119a3f6c57b0afa1fb2730c2970a020a4a38cc00d03791a1634287188ff3151c2a287f892530b0c15881f31bbd1c3615f82c1125103f638686bc81f303f400780f89cbf07e40f985749cbb128c2a74e5b85920ac409b870503e60a4c71082968bab16d42ea462589f2189272cc0890379395e172843c86230c442d04e558b7e18126f7c3e307c20b0c6ca4afb83e637bc11e823b01a62bea729c045030939460f985c3052d393e35186669c9b12b417e4dd781c230522cecdd70b39392e2a480e1054a304a1ecc103166215fc1ec87129c9311ec2b742f989620be2723c34106e539162e1860c9c870c141c34e41821604b209ac1350dc538fe21c83709c7b12c417f4e3b85fe12b41b84df989a637e271cc5bd056a17ca30cc6190b6e38de2c186048a7b07e429e46c587be1b126f6c57f1bd938d625a854c9c670fd409646c18d4e1b026f2cde5077938c602382fc9c5f14ec6b84e2d886e0dca16ac58f05aa1832715c063066938a61698e249c4f005c07a4e258b86181a711c5bb087917e620f85f89c3f102c70f4e218b8e1a7a70fc26b1c09387600e80f49c3713fc0de43859b060e141a34df784ca37da70cc3050711385e255851688b30cfc21e4115822a1162704c119161d11b6220854708d9380e2bd8ded8b6a17ea2bbc137029d15c619e838689bb15dc239857088db119c26e83bc801300242364d8f8112029a384c5b70c091bfe0f982508dfb0cf41c446f78b0e16b237ac03d00820f3a377c2f31b591166087802686df11641b746e388221c22370c4f30a311b7e2228e0285db127417646d98afe37b2110c2211c1105ee250817a8bbb13d42ee4227834e363a0dac16f044d06360b2818c82cf059c0da41b982ce06e2174c2df05d10efe1d683be82f3058c0bc437d88b60df21dec3ad0779119e22c84668bf7) (q (ReplayFast.packedGroup 6 0x1e922e7c0a901d6244452081dd14ba29e452c842d0842141c0e881cd0b9e17c44f48a1f0fa2247c53581af124f03244e6491194e62a740e281bf038e27ec51a8f13156918ae07582d90c562982386c70d01d610bc21688fb85b20a62386c0eb0b961c345518a79139e07140df89fd1e2628f2386c42d08c2108438685ef0aba1f5677f89608e1b257c2308ef68b9703ac2e582d9125a02a422f83ed08c20f74765870d03ba290452c8a790faa16bc535859b1282148c4a647d5898a1f440cb87c1143e01640d489cc8e1b29cc0ea8a4f0e1a1f4451a89dd0f811f4626284a90f5f060c00581968e1b2a2c55d845f07da118c1ee8ab10b5e166c4a080ab115d172e07585cb14c118ae22f84611de9172e765892d045b077455340eb81d608b475584f91d9606f457a8015001a022474a85cb145a2a4c5068aa713e2072c49681e3032629222e5c22d09f203ac0de800d1d2a022475585cb0c561c344ff81cb13c11c361168ecb09f206f404480eb001a3a542e5862b0f320794386479993f6072c51a470d82963bc2315ceab08c6282c315814b116d18ae0f281df153a3b0c523422d845a03ac16e45cb88c2118c2e588a512622bd438645cb8b962bd43ea45cb88c20b0415d8af5127108b607583ef07ba18ac4888129045a2a4c5428a190b96278c08d8796845b03ac216842f052e244475d862b07ba0fbc094892702de117c1f6846108c610843e887ab048608b42f98abd125e14b431085ad09523c2c6bb818311f606ec00580bd0f32282c3d78a9c8f33278c776879903161e72497ca891505172e4f885cb1525249e0758af4922303ac57a862b01d60fbc1ee89110f561f0477787d10faa04b40a580c31402281a488c42f085a22ce11582968fab118423188b3114a0af445447d188c2118c3ea87d105760af4459462b81d610bc2168089037a2bd414b8479122208ac06481950c5524461ee83ef0252118c3dd48fb8236047c4e145cb83a22a92075c0eb05b2172a075c0eb09f206f400a82c30325172e0758243085a10842f885cb11f61f041618ee891f703ac12188fa8b9703ac1218eb50b9623ee3d5808905862ae22e5c45f08c61f0449788b1128602ac50840eb88be10b42308463084203ac16c85cb011e3aac34f80bd0be211c427f800b0586060c77387ab1df63ba4496894f0a46250a2e5c0eb05b21084216842b07de0f742e588fb09f20a1c0de8239047600346e784ab025a37640788519019a0bfc1b648fb88be1184296842d084217c47738efb0f5624b477e891112951eae51989ef13ca07344fc45cb884210b41f683ef07ba271c2f887ab025204b411582371e16095c2d585cb1e02249c50a8a5315222acc0d288fa924f258c493818b14a229346c68a4a924f118477189268f57108421685f1157a1eac55b89110b96068c2598a9913b5271e0b784af09f235da075c0bf05b20fb41ee80eb0b5e2724064862b87de0f7409689c70f5503ae2108089036610b42f881bd09061204238816f050e0fac1f783dd0c5615b473b81830472032403080ea9b9f12ac27c81bd1b9e145a4ddc11f0f2d26e64d789b90c2626ea6e7c01d1b9e03da78cc48103793c5e04481b28a0b1414245422782ca089a55cc195148711e40de49cf954629e40e38ab8938f271c0648a43144e067c4e74a1b9e2e286c518819d1495286e0d281ab14353c5e5218a870342289a78ac4a903053c4e0228e94939312a413849c78192271c0d4819d13913c4653c81c113f93c3e26281949e1712a454cc03f030528ce51981cf03962a624ecc9d91e16289a786c6650c6e0192785c9cf035a2a1a784c6370cc93c1e23c8518946728ac0e88a3293c7050409f89e2957b2af42318f0711ce057c3de4f0782b2056c3ff4f0591ce05643ff4f0389de059a780c463130623340ad88669d9b05743d1479988c63b343cc4abd88c61e9c40e815d1105280650089ff01863ad44e3c9c70346286a500c19d035606a455e8a0101862722777ca85145a06740d581a91ddd2596264819492c711844b2895b0c2a258a3d7c1e50f5d3bfe4ac861512b9277654581ab03522ac454f89dc9423281c4ff81ab0352284454f89c0948329040f181d71409290650081dd14813bf60f18a07033a27fa77dca4f1516067451a4ef980b6064a77bc9610c26256277ac1dd0a5a2a9a779c4ed0a193bc623188b69aeb0de46ba4eef957a29223d7c4630f5d20463cc815d10212bd6217842d15e927664ec81af035228c24ecc9d90356271a544ca8f0ba22a22766cecd10213bb652685d114a1276e4ed89d09dd701640cb4ee99dd228f47758a909dd33ba47758ab7956e2a0a775c1ab033a06a455e89109dd328ac2e78a32957b06540c984c500b227624efc0590325276e4ed85cf13bd2a7e02c85cd898a065a2e5c5cd153e2a8c2e58a98956f2a242e78a908b9b2af42e785cd156d24465238a530b9e293247dc45f08c623ec48880ab11413b9e2318ee5905e22740ad89149dc73b8c3098611122d3b8e491861512313b8622f8461124223e4291890e9dbf050454e490580a20192451cedf11460aec4824edf85820af444c4a13942628140f28a729427076c0ec8a128d1b1a347674edd8d5a026a75dc3ef07ba3aea76dc1970036122a76cc0531d8d3b5e02c8ed58992065a769c053031d3b4625c84d89d9f) (ReplayFast.packedGroup 6 0x35e09c80d68813162c29e431188120c421b7c44106dd11761ff8e6287b311741ec4d8596e236126e9cb0306d9373e29b85749b93366c14b47998f322a726e2c3d7149217ca6dac4ab0ae936ce17282e106e5175e2da85d69b370ed41d981fa92f725ec30989789353201c30988048db3098436c49a79352184c4d34d778c3e37c21d3c40f1b690c161d383049ac70ec472b4d59988e32240e48b5e9a9b11d424385729a63111456d40d783ee035a681c33d071533ce17a83ce99d71a6c3664cb7867a0e8c7214cb1891636246e4460b8b1e0b2c3054b29965231e40cf8cb08b3b16741de4c8787d204246e24c4d86160fda621c2a1028d168e26982690b451b0636084669837004401180f48faf012c3eb4bff87c238ca4f0c6950ce11f1e07389e08f871f0c05587c696e305c40b78292857709a4702424d82163762081c1030576093259cc4ad095636b259ac04301ed2cc670d8292960712b428b46fd874a1bf2577c25f04d2240a51ac4790a2d1abe70186af14692ba6242851695bb05d462942ef87520bbc1b64abd8c420b7255cc057004d2ade03a8124956b101c6fc4ab3805e05f24f0c13913c12a9e71d836c81db03b409242f38ad60bcc1ea4aa5867a0e941b849378a1224da54ac1bd053928d62248a34952303646f14987930e134c48646f9888a101437c46e9879e1ba46d94347868e10f22d0c9ad0b4225d2168c58f05a239124d6c1fd0b42151c4d645578ace155c24543478b8627bc14c8503068d2a2e6988351172519d61718674951318f43194669844e014c3344a858b1a183253ccd71053529ce1d3832894df11bc724421d9a1a087462f4a6b88ea121c2b7494f88fa0b8c24182e5129d299e23b847f09c5259e131896694b30ffc6f24a53809a38d2528cb031cb9293e238847909c52936024818494970cb42734a498092399a523c477090a146250fc193032a01744ea46b788e61ada4a9c2c1057e254a505ca1f1415290606a8296946b0ffc6ee4a3388e212042b745d38b6a174a516cd2318b606b45874a1f8236047c56e4a0194021f8c13487ca8a9b12c4023854c8ba7174c7014a1987ba10f2507c4ab095a0f5228ac47309021452505ce09180d281e6058119162528162bd8dd2940309ac13688fe84a7151412949ff858e2ba24fec7011b422cc2358c11b0d6127e61f08d9a93e70b1c16e49f1858e38921dfc4ad077d0c1618280b493df11842e18b39053104ce238813292d327bc132826b12d127be3f2825f0fd127ae6b18c1b077235624f4c089004d279643684d3105d278e41d84a31e0d27860fa80d7820a035a4eec3db07d204a23a3c3e11c151cc608480608e5f0cdc19884a70a9901be398872f004d01b6036800100dd1d163a28747004d1d5e3aa8757004d276e1d38e1893a705b476d49d1839e3aa2236c40508d907be10281ee8427086c109437f85a60dfa4e7c2d11ca127362058df68ef70adc3bd483d888220f23ebc4b10fad270e25f883a8a770224621417b807e36720b1c16302f514e629c848108f614ac29d860c87af08dc1eb438d8af617ea1c2c38d07160c3473d437b872e0c0c1bd4091887a02441c247038af61c0c56d49c1826e118c2de8455087926fe6848b8106a2340a3bdc61f0aba153a3b3c7670ef6085410f8c5a8ef734246a6821918d11d9e6938c87042235323b0c77b0ec2150c3b3477b8a8e15143bd46b187f611242a186170d620ef22e9c711165a174a4ddc711165a2b6a4a0caef128206bc0d68c5c92c70b84243847508220f3c6d680f10add25865ef8c0904022fa24a7c529071d2536159894385860b723afc7910a461d7a4a0cb35196e067c640493f882a0cd249cce6f1b0124c63bf815b0e7122ae5ff8b708e3722ac0ae815b0e3524be0b98b6d039a2d6a145c28b08791dce2de85f08edf1dcc1ca83990edd1dce3b983970ed924b603c8415066124ae0ad873a924f103c1e749119222249c62e82071a15249e10081ff18d524466268ceb042233ca455c72102b21cd21a2c2c71d1d02d605a8345071120f61fd84668faf0f2c17f479788be118c455893f015624aa394c08f1c351c9e45587d702b220f2386c15f1155169e0ae87968603011c2568300885b07044f740eb885e10b407585a70b9f0ae414c45cb8016003405e45a781d60fbc1ee85a70b9629745028a61018602fc06382d9139a04b44f48a6714f2296408f814108ca1e822e5c5a70b960b642e780c9017e285450383ef07ba2704096811f017e032c3158a0e8b9f0fbc1ee85cf0e4e07145058a831546030c06389d1025a1c3454a472787de0f744f089fd13d6030c06389bf025a27cc386c11f0c5711943fd45cf81d60fbc1ee870d0b9e27844fe89eb0186031c4df812d0c5627ca386c3ef07ba282c5418aa30186031c4e8812d152a18ae08f84650fad173e217842b07de118c1ee81410e52203c41e872702ba1e5c094812d01ce030c04b8dd48b970fbc1ee8a93150a283406180bf13a627c409681c5028226ea2d3c5cb015203ac1f583ed07ba1c343158ecb122207745208a5914f229742e78a6f125a287c0e589e9124e16bc6ff85a7098a145c28d84e510be0d9c1b18330924f07f40f88a6b0972166c0d5849509ae1b3432f817d005e249a496ca7914b20fb41f7846307ba12bc3e881830b5e29ac024859b0252)))) (q (q (ReplayFast.packedGroup 6 0x1ddc39dc451124d1c8e72b87230e711c760af871c8e47057c6e687228e4b24ac3a9873b0f06057c6e68724925724ac3c14bdf9bee24825adcc89175e0704672496388a2258a3a6c9310e99082e1058bdf040a083471a471b8e361d32497c92f16b52586103896119ce312a4b0c207042a312a037c013004a008400d806e8eef158c07a47338b7a1cca3a5c56311611cce23181371ac51c7e399877702b6057c3a58dcd0e3d22c620888b084172f7c4b082030416317a799c47d0036065a791c2cb05b93bee24b82589d832d445b581c317113afe2298dac9d470acc28d4e8d8956122a742c1e11b5d2ace02482311b39124610c8ab285d7124418e82ea9c0f360420a8e069bc301240c14a058c2228125a2c0f11bc12cc612f8d0e872f0e5c4ab4ad99662300c08f8ad89663046c08c8b08964b04645904947828204fc5a24841858a3a322c5c94710823a8a0fcc58b03f20952458c0f107a5207e40f81f71df521066e688b11082251a22ec5470afa097c22e49cf85620b1c16889cf03e604ec598487381e23c8a421c3e10c091f7674283168e1b20fc38689451b9a2c92097c12f05391f6e29b8872846708cc748470d8e1a3afc4a287db108625143098ebf0e1a3b043ed46d982021b623edc7dd0c261f6a75fc2b30c1e0b743ec82c51d7d18be2dc862f0d6d3cc615b8e509297183c4a6470d868a1c344a54f2985ae3a3a1f5c03107d51c365838f288b4f169c3864f2f94a22bca796c3a906e1169e0ad85a69083056c4204f2b832a25942c687089e53252430b89449e4f065477c819308fa002c6c34f259d163a442a74ec182be2102421c15f10853afe4a2815d115939be249831905d233ac26a497f89e6385a464c4a71c61218e2cc831f035e11a238ac08303ba0de473781b8805b0474016806a8d4f12ec26c8ebf1abd1a962088dac8ca3069c25d831d09323b0411342eb806e0baa0c7c0530976069c0c7418d897606322fcc0411c99119e6758468883f364c1e9441d8b0e105c6bc865b0b55106e2c7825886fb1854202839708360df435286a70d7a1c54233841d0719106e202857b083e106c07e4403889e0a9c328437b8806148c35e86a51b4217e41bd47e991921fa44bf88629b93160c712497f82be25fa6bbc4551aee16f44e082b3058a3722791c563074d2fe6229843c919337344bf8bf911913c867248518906b0b6466c42f1887210a41d482f1014a0db2412c413066d0e0e1c1852c904305c40b68250901b20d441082c1057a203459388249bef185448a43eb892637da002c1370b860b4c14c4003800a000c764432387d60f7c1f983e51cd60c8c2724da59b4a30bc0d38b289b4b05cc0d68b28831b36940c64a85832a25945424dcf9aa233640eb8caa94b3151c52c48df8b0e105c6bc85ab094a373a407c10501ce23ca3d6c54704d62962386c7ad0e1a203a45dc8df1175238646f88c0917722ec46148df91c223c42a488de91c315142a388e09b2f365c04f4f1f863a3ac245dc5431175261e4c3899c9e3b0d447584a3588de28d2559c49f1565321e0828c869b3323bc29188d8859f0b3c6cc46ed89ca138c2c386ec829f02fc0a74f1b881e114c2604f0984ce2b726f2cd0f18de067465545979bca166c2cb8d469bcb354c2cc8d4894a306a40d18c288b6f32840ce8c64844316dc528421d9bca088410e4ce7843e3122104c209040d312e67382050432312a673cc53041a339a780c8b502b21f7a77fc41309c93bf61618d708da31a243684ea58936073c7524efb8b0e095277ac10b04a93bc615882dc995f187c6fd481f903e0a5401e80fa811b02340aa4aa99552287c6574eef85ae0b6c68b4e0588b2122a02bc0571c0936562c38d948b77017c0cb44c18bde16a42d584c10b753bb630f8ee999ee31bc1008d0e80e704240398d809dcf353c63781c319b13b8e2b08edb894616a2282c3b1076610c4219850489d712742754ec3894e0bfa75dc34b06360ba22a8c3671b4513ae1dc82eb09d615421cdc37907352db60cc819b00ba0fda346c68d02f92d6e5b68b5b03a2071c5a64e8380623a0c0344e6f8162191c33c4c01892a05f244fc19d02f91f3e48b889f0f9e057c418489f9cde373444f4533859a3a3a176c53305d9038e0718217041633ba071cc0b04023002068c0d101c53ad6590831d1a7121ce1178d7086870d0c1c744438882110c22388729d53247430b891e9d2b056c477474582b62272037c74502b601ba741cf0902c51136226844f13351be630b85450afa1be2737ce6f106139ee30b88889cdf056c48b4e638c2e18444d9405780ae0542046c41700af04b40948057007a0232686c4a9030933d61da83af01f525ae22b843c92032404269896a99db014464bc02b00d131b624784bb063e1362627c493044e22ce174869b0cd5055e11888b282233a0c64b811102ad081e1038c4f19ea08446764207840e31b41008d0c840f07fc1038c5e9caf24c43a84e5185920b72724c4f909ea0a62721c4c91c3600540cb4e3b882e16aa71acbe1041e317a611cc231a56085c6454e3381a603d2705c3af076615d2081c57d04c6040a704c58f0c1938160838154995b0af40c58cac9bf300ac24783511bef0c741744de59806302410f8be09bbb114c2ad85c08a07140c0de46ef84aa16442afceeb025914f62af840f0ddd) (q (ReplayFast.packedGroup 6 0xaa44e581a912420aa44e581a90a4201ac51f843304de29a478782d5113909be15489cb035209ba154c189055214840358a3f08660f9c77584c514d206ac49082d90c190aa6290806b147e10cc1f383db14ee18141548eeb098a29a42d781ab0b362492154c52108660f9c30289cb03522482137c4b9010a272c0178c010cce1aec24a816714b60ebc1f483db09ae13642cc830f063e0c7453a8a6514c60be43eb835d142e04ac3bc811d0fb107be08f826e831314840358a3f08620f941f383db0312297c16c8a7703de0e3c367823594d216bc0d5859b0f9d07be0c48a5f058a17dc6cc88b68313059c21a84330b9d059e158816682d30c74484416782ce285c08d816713ba01ac51f81691396016404287c5035617345344169810a0f6c0b383e900c604ac50b811d0fc9059e1d780f907d20f6c1da80fb024300f4096408583fa084410b82190402296c50b8a7514aa059c4f3808514d206ac0b389e7076a194c0f78a630242272a0b3c04319e904860688a6d010a29a418e81cf02cd03462f4873e810b0ecc25281691c1629dc2f4870d039e29b2035c78300d608441008a5b04ee2952035c19d075e0624332863700d6128424d849f092a298c5368a7514d20c0473689e7139600cc029806900ca0c3c08e87d7142d01ae0c486650c6e01ac531803901a2279c090824514aa05c411a808505f508d606889e7019206240358a630072280c02a86650c6e272c0ce8ec8824303444f381890cc61a240ce83af076a04841378a17022e2cd2068c783031219742f6806b14c600e419386630c9a03440e58693055107be1d783b5007a08bc07d40d194b607bc53a827714aa08d450b811b027a034211ac03d046a33d20f7ca5b04ee07bc52a4327831201ac53180390cca18dc17dc19d0f16272a114c431075e108c17d406b8cca18dc03589e70eba199c35d819d075e08a43c989cb1cda0c9c5348e3d097629d42cc84d68f2700cc0ce878b80a63b22114c06b13ce00cc0ce82290ebb010402589cb142e014c3ae42298cce1aec332863708620ebc211822914d212ec26c830f05f72a9c17d4229875e39b476189cb061e014c034406b8cce1aec3328637033a0ebc023822914d239b476189cb061e00bc029811f00d508a61d780470976136426b830f0b3238f453a41898312227c0178033139603244f34189833a06241d783e707d21234250849b093e298c5368a750602279c75b81cb14b617a4705822904ae295412287e88f0706241f383e904b2297c12387e8810b00ec1d883b5010a2ae23bcc1cd037e29b23bbc3db14311d760cf802f042e0474786889e8a4b11441b8439b86960e6a25ec4bd1d9e2784292473f8956382a301c46f08e214a210ec3f10c060e1a109c2131742356c1a78d5c8427084c6b2834d175d084e1a58351174d082610e873f04262f8c10c8c12840f08246258206841308244b0473f843a084c108821517d1059e1a885d881cb13c40eb8ed901ca059a145c28d05150e6e3b6831b0d3a1aa41cd472b973231ac0e78d4a8e3b1c7439f875d02b61caa38ec75d016e02ec16281550e56041c38e44eb92e205d448a4037806e13aa3b8c031189d176601c85d88edf00ac482441b8216106a3b6c4991d7512460d484908ed713cc6d7444d888e11323b0c61f1bb91d7e4a780b68a070254281453d88a214f23acc49708f21a7a0c8c82103210ad615a8afa8b3b0ffc2ce45a3880e168a3a6c13b13dd174e30885d28e67184c69842ef88a20bba118c231009203d2391c585098a3aca204c5c508111c86119841e8bb312842ec81628e3f011c18083671cf23932360c49b1add16566308c590b2a317a35ac17515c631640d38c268bc72224402815f136115b62288cf284930924624453188c610f41f48150811f05bc0068021011e361a243cb411692081459f445b89363aba1e7cbdf12390e062c38620865f2e9c6b281cf18f90c4647f882302be1f12181c6430c75048608d826e81ff11cc70740dd858a02ec73840c581f6009c08486e2816f24c406283030e421cd43a880b707021de406e8013004a03dc38f848308fa0b14299878b164e1dac60b875c816f031439a83030e421d44391871f08b61e1c197877901ba150c6ed86b50bc6102c17082e3164e0eec3b583e301fe15f413280b7062204842688e2b0ee10cbe39183030ea2164c19743039b9a1d42062c7511b9a031211bcdad046e0f3a062c2c51ce202a46e080c50e9a1c8c2c9832f090e0c0c36087610ada1c7c241847d1c5214c43af8d6c8d830b1415882dd018a0b1439185931ce202a419783031b8215b63918593090611f4310852b1c890c0e3a6871f05ca0ec44e0853308861d7c1814487890e11d42b687330bc22102197c13707760f8c16282e1090600841c086c105621d62062c723058a39c41dd83e3018a164c23e847509c5031617082e3065e031419a47598eda1dbc3ac83ce8edf0ac41178e608edb0ac41708483004236b43acc1bd1cf91b061708013004a03d453583d28703114c39943038e461014181876f0d810cee3ac8db686071c7c3b7833b07020c0c3b6475987ea372a3a6c7230c2a185c307874d10821e4a3a6c60f06fd1c8e391874d0e461c9438f848308fa006c09b82c5160e224c3c5876b0eba14c40cd8523195a1d623a9c2e10026009420784511b5a) (ReplayFast.packedGroup 6 0x21cc3a581250e8e2cba077c0ef0ad91fae14987eb05312cbe17e85ac95f70ebc29e84511b12381222cc5851b76362422c4ad7925e1c3255cc7e912b2062c48a496f871202da234c3cd09c907860f0851680db11a44b7806c94ef0ff42ea4a758b0e3bd2538c10900e204b2536c4551b611ace1fb85bb93aa16ea32dc5ab0cb616ba1dec6b3077929ae2518dc691bf161c08588df04a929a62a489b494cb056c47548fb817623ea531c0c31ce1143e28781bc85a70b4c09b829c94bf12e473749ab88f626aa2dfc5bf1c6d296e066837493571204295491d81761bf2048c4570121237618f891c85e30bc432545ef90fa17bc6e688dd02b626aa3fbc4170c3e1dec6ff8dfb0c1a3b8c52b8bfe81db01d407645ef90fa1fdc0af89aa8b031094260c4370bdd0ade15b84550aba1dec28984c08aeb16a42c085748ddf0b0c3774a5780f2139252ac3a91c0d28fe16587c8944312a425985ac943b0e3c05b481f8216365440f4a1984b62b7250bc61f1299280e0518df493cf279c5018c6703a22d62501c1cd039e2e524f7c509130d279e5d48c7f0396350a4f0c2c90165272e0778ab6937706846494961968630440e48bf4929f2c8463781ad1a9124c60e48b0e9257393c19e89228d171a2c6638ec10382316a492c67b1d111d063a08cef18a2086467f47418e8231841068d2a862f399c18b854e9247002c00a80a6923b014c25d8bb4853716f414d491b884a10a404b462785c60b941c380b683eb07d4313477385661dca2dcc4530b7215542f7471589e21c52422c2c1108901de03b833692271ddc6d6467b803a003c05343b3876619ea393c3af17f1169e2d3872692133c04425490581c237ac6bf8c42912f225c0ad88fe91fb005c00580fa91f702dc05948f780922ada47ac41111e9047e6ce8ab3156d046608f811902362bfa08fcad7023e2fca47ac453055a1f7475f48bd88a60f52451c8a317e633241078cba9147228c5fb8203197d228e10d820517e11a863ee8dac864f13cc35040e381c60c9c5f5489f84ce31823ecc0db0fb120de0068836912b081451042239846088c10c821b17d5088e605822318c1210e68a8c05044631523f1c4a9030d1f661338be08b1b12cc72944e3960e0b1c271851f0b1a39123e4c61d1b911f0e2628eeb0f85106e165841a8f8b210c50f46ef9bde042c37f81f30ddd1f0e08582951b02139a3dec0f102491e5609b82988f2716d44dd838c8f0723dc44d82c11235160e2c186068ef324745ef8e8f0ee33aa448a412b914604ac47a476d88a2103c6d6408d820e02346fe475d88a2391a1b5c33d06d51d362e1829c8e8308041028c8a8e7f06f4281813b08791bee1fa83e1019a04b2349c6930df630f40e48b548df7073c0e18b6e8d272e7c63981c119b51a2e76081c9039e30e2344c74d037919a61628ef08cc7126401a82e88cbb12540d68d6e8c9b014c0cf80688c5b07040e28a288c1b11bc7834601834e075c27045f78102067c0e080e48be7180c37045ed88aa0dc2270c02b0cd10c86253832107ee138420782fe8ba3114470945cf8952138a2a6c45506d9151e20983308a4312bc0c3449f82b2231a21aceef18ee080467c43b58c2e25c21d9c3b50765108e0058e2687b7152437d43b582b2056c3f143b38f62057c45e43b182b61d02193cc61040631420b3c16715e50bee0068e1c85f3062c12d8c9a820718b408142d582ba2062155c15d10390aa613580df0a8e30220c4c3e3031237a213ac15911cd08d60ad87bc83df216c0ad8974831312942d7417d8316324a0b3c167194505de0ea81dd194d05a66e9851a82cf06b4614414581f2375a095c8fd057e2252042c5e91c2d00fe1f483db0259000e01f89cb000628741f483db02ce0f5c50b8233055e296c4f3814514ae04ac08e80850f29059e01f8a7502ce000c50e804914ea272c1f283e707b6364c0c18a6314ae12a453485ad066a16640d7816882cf295c01f8a1707d20f6c095803f139604740018a1d075e364c53183b90f9202160d181af147e1f44534403f94ae000c50e843307ce108c1ed803f07ae29d454c8f0b156611bc2578a690b5a296c2f98a6d0b32174449181a51dd628fa01fca1714ae000c50e803f075e0f9c1ed8a991e16364c2598a6914c629d42d683b90b32244c0d28085147d030624a81a109761362001c00314ad02161d883b502da0164013843508620324061809680d70c743b84003810a01ac51f816d07660ec40c48a7109923b5c4e5802f0352000c279848b091a128c255817d14d229d433185990d12047c13a400380d628fc0c48a711dae272c0d4802f02ce296c042877902ee198c344800303de3c3a001c16700d628fc0c48a711dae272c01781a914b61de404281770cca190431b80030cc61a4c536823514d2030453182a9055629d2001ca5b13ce000c34542a9875e0f6c2a6804706be2cbc71e40c180d628fc0c48a711dae272c01780850352059c52d877902ee19943478a6d063a37e43b689e714ca030450180511d0508d60358a3f031229c4264816714b608d453b826f0ef21c32137c4f30a5508d60c48a7102ce10d4219852d0c020a620f7c24103dd06260c48167086a10cc47d4189831214840358a3f08620f941f483db046a1b3c54f8a03071e272c09681a9023e1f0a11ac3db14ee0f9c11a41898312))) (q (ReplayFast.packedGroup 6 0x45c4a280db182a0bec15c8043089a03d215ccb9d083a292463781c10571113618b80d51dd110766a7854f039e304a203c97102fa04c406b8945083a101a225c0f51c66290220ec11701f2367c08b81590aaa1132203c0d70262036c20382d918063034133878288032e0462981c1198105f64b8813102fa035c08b894501b6305417d84011b3a13ac6374401808601245ce8c6f039e07046a782b9836633620bec97101ae05f42f7840102b20ae409880d701b605f408b80f9080f1074601417d928a035c0988117075e1884207840702b2112c28d8db902fa239c46983bd062505f628d8b2712da05f41de8d088897035c0ac84070c42103c4a281310a7a2934225844d9e12226a225c451022e0b64593810d1cfe1f6c710441d964e25b2203c62101ae036c4a28131022e0564203851b18220ef42f14407881e045c3a9873b0ada0ab45f18c0302ea08045fd889b02e20fe616280b2877b14244cb431381322e5a15dc37506da10e40f04131826225c2118c4511cfd04c6159813101ae08c42f7840102b22c9c15cc8e90baa239a118c94501ae04c416d8159164e23a415d840f0e42226c0ba889e828f2ce40f041318566035c0a3813104ba127a098c1470462251406b82db01b6302c15c815902610ae63f183d70b51051e06b896d128a051c06b423181ae08c415c82bb822e05643d28e1f11cd0ae60ac88e88463035c4a28b0d028f036c08b82db07760fcc1f182c51ce2167c605823101ea298c0638c6100962c4c1988d2102ea347418d890681af035c4b8414382f63674024812481af26cc4a280d70ff6373420b81470286161c161810b052a207c12c817b01920ebc3b0855f0d66217c23785170f55050e20b81431d2205ec3878b2e82870ae44a981430c3e3bb46878c6f0432085c6a987db1829050e15d82d91a02050c63142bb9a1e31bc0a1c17502850ae64638a191135051e06b87fb136625140a385870586042c126825905b606ee391841c828f0acc20b8dcd023e04c416d82d712a62aa463b8d17033a050e10c890304b624644fe844e8263231c44d817504b6317a06bc9b3128a035c0988143028e17bc4d7857b11c209a448a414785660b0c0858b71164e16f420888f5024e390403880c30ebe192c14c85030e4e2a4c51581750f05050e4d987fd0af6050c2f78a0111c1050e06b85bd0566114c0a180d7128a1ff415987cb14022b72098c131028e23d42f789af0af62f843f44147935e3734159814715de254c5414147918e226c12f8adc826316f415987fd0fce0c4c5f085ef08a604c40a1c2ad1b8a3a4445e41318ffa1f9c12f82b318a605d43e540d78286035c1618abc81af050c59389b3128a0ae415d8131028e047c06b4147849a11340a385ef01c20fe41de89051335051e1268de301b206ec4da89990b6a051c32b8402837715ec0dd81470caa1964364870b1896168a0ddc99b130a2fd448540d79366050c15c80d705b606ea1fcc9b514ee26320ddc5ef01c2112c26e824d04461d040fb80fb00ea012c72083f90baa26d44c7857b135a2c442ce40d785862084085841101ae258c60b86e308a2390409d83410186033404b8bf9037605a215dc24d11ce239446784070576226a15cc143164e26cc3fe87ff0f6e2fac16087de828726cc6248dcd189a0ae42f781430ed2174c55e84110cf61f7421384290a7618845ce453b855a394c2c6853b08e629e41e9467b85b2343c6378b9d0432080433d8d531d4233da2e9c769136631246e68c4d0ba60ae42f7814312c62af460b82d917391da64d98c491b9a313415c85ef08221c844d98c491b9a313415c8c010bdd174e3b4878117e21e1215cc44b01c20ae42bf8be1057e26d456d8b231bd90ae64c183bd1301050e4d98c491b9a31344a2809912fa114463687dd157a0ae454182d918de050c0ba81cf043224642e9891692fb266c4be8bf1133131b64d98c491b9a313422887dd1803104416b82db12a62aa463b8d171802067448b4c4d936631344734c498ffa1ffc3f38c4917d5317e16d8c60989f3a240924c4d91ca231c5f582bd1169312e2a2844e8fbb104415687dd0d49155622982b30b7a0b142cf83bb1b0a0f8c2aa8e7e98930af43ef4809900a14243f947f98a921fe44044c4381aa3a2261ecc6b1732070466b4c238a7a2ed260bc0a30dc604140848a0298270f5c6374c0585b62e5a2d1c98f0b462462600cbeb1a2e09a448c4a839a02287e16c8d0e82fb2a0c4ad89831232287c0be4bf986e2033c1a08dd497eb101c15d4bf1857e2faa586c26b161925b6133825d120525464a8852312d92b6e2a4844f889e2b6a5f5c5450f2505160a285ee8f27113c3c94be184be2382269c4d3131529660068a58877b0ffc2a183bc94b30d0455348e18896038452c47ad8f5a23821c2c62707092f7e2478ef2873700c41cd472195661c825e5c1a718d90b4e2e182d28cbb00bc32e466386a2198a0c4c3f5031103be20880ee95532aac5544bb58ab63c6a5d4c1371aed2e9e1f78c86974305b4793462f8c5e153a5b7c1dd1ae922ee0318da48f5b164c45d40df81be1eb233ac675066d12f61bc81e309792cfe09d83411961035e07480d688bf117c2c88c4c826b041c09a4a1d85c60b9450e4b359a1633040ee8bca965f2ffc2d6408f811e386a439c64b15f51d2e20b856301e2) (q (ReplayFast.packedGroup 6 0x1a7c6a982df17b601540f1846b02ca12e42768ec7031a19ac36a86b90a82142a08acd4f18de073c194404d815e35446a7803506922c8408a821719b207245ce89c91a92123c6c986670099085e5908d4f006a0d241218cab042e352424781a71b26013210bc243195600d41a489c9173a364c0158375018e2f6c03f809d0c7e093c2cf8ece822b2c840578d511a9e13b401a834918de126c0e78b9d022a32ac0cf82171a9201341af80bf1a8212f45ed42179aa2067c6a780af038633640e78b9d005e126c01a80bf17b6078c34681fd01122a845518d0f0432080410b8d5319ee305425285371ae20a3c148816f0a0606f438e843d08f2388c2288e5e822b353c0578c6f039e2e7424d8d51006a0d2408a8d49129e0e6c5ed804d06be3504681856c809b2c840268d38822b02bc6a781c319b2073c5ce8089037a120c23c847102de2a845518f0f036a065c08a805f0dd902be6a88d4f006a0d240578d4917be1b5c33982e708462c8422d8cab0f8211ae0d28d0e88b7090c66c86e701862f6a211c2e71aa200d41a48bdf0db61a741f58302883b0a2c69742e79aa200d41a48bdf0dba190436b867318de0b9c66c86e717b60cb41cdc0bf17390cb6019866c85cf00d41a48bdf0db61984637865d164213b41738cab03423a94194c0c917390b9e637865d164200d41a4885f1cb22e742af89d0815f353c05784a905ce2a6459042e793922e746a88035069200ac17382431956167c3e042e799b2020404f863b0ce61b9c7818bdb0d9e373a057cc6f006a353c0578b2101922e740198349153e030c5ed807f013e18fc3308de51d4902be63784eb0f81029e19685e2813700ac03f8ced15120272026ceb507d633ac7684035809a026c33d804d013603245ce849f18de029c6a080351a9220fc0e08cd90ba634e42568da2806b029c6a080af061e31bc026809b01922e7424f84a305fa368c69c8cd9038212841a68034815f026c0648b9d0b1a21d2053c0cd01370134590809b1e262e740538d41015e0b9c181cd931a71029e026809b1e262e7425786e11aa22c8428d8c950c1a336401b8d49014e0c3c30087af1955029e04d804d095e146c30680371a92146427b8c9519b23c4c5ce86e11aa22c845508aa308d60eac75a80c70c020e3c65583df07e22db474589e51c0221ba01bc5c916561c3c2e781831b260c3c0fe85930aba012469c8d53006e305204dcb21009a31bc04d8d41014e2e7424f83031a920ca4187864d1a72128432a43039642026c6a080a7173a013424f8c6f0ba60c0c69c84ad0d910ca62518dc71b4632ac66c85f71b563542053c09b1a822c84637802f009a02fc5ed805107360c3c1948d49129e0ccc0348047095a18c405386e10d8e02246a88b6f19b10ca65ed8d41009a36ac6a883290ad90e6e04d8d4116421674436409b964231bc017804d01962e7404d830f0c9a34e4250865703821b2466c84ab09463aac6a9894f17b633b4319865f0922343a04dc04d01962e7424f8b2118de00bc2aa80c717b6014404d8d490606070428d8cd91b46108c4134303805e196204dc04d018e2f6c1d5837701962e7424f84a31b8e368c6558cd903aa07040588303013502be2358d39069a0c6c435404d9a9e0e6c5ce804d1a820d3c43a404d819a2c8402680af064b199c6a440af87362e740638bdb00fe353c057830f064a34e424c8f1c815f031c5ed845b07362e746a7846b075634e41bb8351015d01361cd8b9d018e2f6c03f845b164200ac6a787211a92168c69c846b096a294c026830f19da18cc31e853b013a14240c28889083a188a390c39b173a353c41483511a720c942354667835e343a22dc39b173a2c840158d4f18de073c0638bdb0a7618fc33084eb1d490e6e6a780cb017e03246a08bdb16420e6c4e48d49063e364c69c8333069621aa1cdcb2118de116c0e18cd90112386c0538d51008e0e6c69c45d98c6a019a22dcc6f1642176469c84eb164200bc22d86650cce18dc35d8721094e12c46a48d5310c6343a390cb211c620c3c03480510e1702fc5ed45d998de2c8418d834b09d61762326cb9d164212b4187864d0d9331bc0e08da319b119365ce849f18de00ac04d863f0cc218d432e8d490d922f6c367864d19551b266378b9d09d633b233dc4af1531127603f85d2806b00d46cb82e885cf127c173830f1a820ccc32a870f093a146c4f1855d1aa5196676e865c8caf127c04d863f0cc213ac7574655869a3ac22fcc31905d1178e25f8b2a8ba70c641a6849389263ac22d1c48f06a23c7a2cfc1a31a1d127e040807f093e3362057c07f16420144015887f013a18fc31d86350c8602bc0ae876f1a1e06a40d18c6f0fa232aa2cec31f063635244648d388b1b0d3c1a68d4f0bf234e2211c9350946108a2b6c37910ed157e0d58d0e8aab2c84637894f033e128c6e38caa8a7701fc04d44eb8352343a1a3c5c3068d127e7558bda889b067c3e044239d6a3522203c1c117390ef676b8caa85f7343c6378de503523b5c59042ed93620ef44a242b988e6120428b40d7928a035c08b813102fa17242038aa31542113424f80f905f6108c60d83b708a61d9415c8db900860d2450183171c6603546378cf70ee60d9c3438d390bb600e41768d52893f101c09880d7182a127c0648b24893f305409e8b9c889b101c0be813101ae) (ReplayFast.packedGroup 6 0xba666b81e317910b9e66881c318c9093e69f81e317a5091661481c3191d085e03f85a28373222c443861510fd06364e48d9d030615842d441798952147a0b1c015037903064ce89970c2e267a057c3e708661812053cef712bd00de48f8037122902861ef83e1099e395204ec8871cf621fa04dc88b10fe184c444408b9952327c1dc8bec81032b2458e8351162d01f62ac8dbb0b5e0f7c267404d92ba256430b895e807326e47318ec5137900de3098920806b04745d94033919234d2016c039005a13cc019867b095e2c8428b80371a9200d40d381831956002c76a4035807200b401984af09e6145c01b8d490cf62c8401a83491e262e7424f802b011632ac029804d06ba350418f809d151201a2026c035069200e401680330cf612bc2798517006e3524789809a806f12fc01b403380720bec637802d007200d41a4804d164202046a0807d19b203245ce803303820cb431f86611ade058c24a8d391a920cac6d4407d805a00e401a8aa115463c5c0d98063173a01f422a83650ed634e42e98d48810300b401c803506922a84551835d06c60d8469c8b9d00c633640e0832d0d5a058a031c4f30e7e16f42e186030a2d0136637802d006a0d24031802f009a32ac0508d41014e33640408b9d03820cb431f86350f16343a040c053005e0d241b38d3909420c6c04082e8814f00b401c803515422a8c0b78eab1e2e06cc2818bdb173a00840498329094612fc711876a8143018c637802d006a0d241ae83631a722e7425080a119b2070419686ad1d5d0286016803506c62e741b0803909e62a845518eab03661cfc5ed80930b7a3a14194404d80c600e401684f3006a13241378529067a01347568933033501360168039099209bc01a83631d4e0e8c5ce8bdb14d60ca2016c039009a3524050802d0142013419240a1814200d401c8d4f009a352400080a7164203346c98374814f00d401c8d4f009a35240008b9d091e00ac0538cab015e23746a040af809a35240538cab097600d401c8d4f00022e74015834915422a8c0638bdb00fe168c04e8d390c7e0d4c1ad824f044e357c0ef841d19b1029e01a8039009a35240508349011502860268d49007231bc050894f03420ef2050c0350072353c0268d49000202845ce40018002199c016cb211dae0632000c2e7000231bc1a4808b1956029c6a0802d1a1d029e41c8cd906920d7c69c806b03aa1c2a016c05309762f2c18f86cb0d9a1b4c19c869b0c6e3b4c1f5802d048a34e460a8cf704560ab2045c0630992065c6c9804f1a723ad41f5803101031a8c31c8068800320e466c84ef0692070c0408b211dae32ac0d08ed7195612ec41c8cd9038613bc247850d0dae1b6c19c86610c9e1b040bc84d700022cc470a4081891e0d246c8865c809b00e401a84bf009a32ac0458081015e2cac2cf80a6815f020417d8038810300d401c804d1956022c5ce84bf1a9e02bc63784a91656027c66c8081014f2c84053832b06e9020601a834900a600ac060863f0101027e27f850e810302040e4809e81830c3c31a8c96815f00d401c808b173a353c050c349039e00cc75286650c820282045cd4f13920bec4e48c6f107233640e187c0809b00e425f803515422a8c4b2819700be017437684710a560cf41d28eac8073022c6a4804d007219ec01a83491e26364c04dcb9d1a723ad424f84928117013401c867b164235444e48b9d093e026c66c84f1015e32ac6e7808b0cd6167c76c408b811606e2057c039009a12bc0c18049182a19ec59089c9173a00ac24f803506921b3c6e38bdb061e0144687809d023a176431f409b807201342578183002627245ce870f0cf62c8401a83491d5604543128bdb195611546f884e7061e343c0d1809a8073013401a8c6f015e085c6a4838f195610245ed8eab19b207045ce836306ce00e46a08d390d1e0c6436980c0881331bc10b8d49071e32ac0d0804d1aa200d41a48ecf0cd618f434d8039173a127c019809c807312541a4836306ce350469c80390bf10e3e6a882171a9231bc24a80af009a00d41a4838f19b207045ce836306ce350469c803906320ba434c86c716de1c2a1c7c2171a9231bc0268d511d562f6c78b8503173a0ca477584cd071e03346a083790abe20aa194cd49006a0d24590894f01360c7c75a835d1a81085e0578c6f009a354401a8349042e32ac1948cd91b9e07045ce836306ce350469c82e7094200e40cf8053063622cc7634329806a013463780af042e32ac6a8834909f23aac6d78bdb06522e7424f8033013a18fc1278de51d9d0ca601a8455009a3aac5ed8d5115422a8c1b183591a82340c4e0828b06f234bc0a58814842f128c6a883490d9e371c5ed830f196e02dc08a8cd9038207740418b9d06c60d9c6a08d3906f200e425082e90d32190c10b82e781922c8210bc051016104560f884c502da128c27c8daf13a63c3c2ac8408815f31bc0578d490abe1f02057cc6f015e33643e08de5009a128c6a8803506921b3c6e38bdb061e1b9c33b86790d3a19041968b9d06ce34e401c84a105d102be0578a9f1bca1f02057c035009a31bc27c8daf08aa05bc2518aa316421f040cf8555195632dc26280b7167e06ca026cd51006a353c057804d022a33640e48328831b11ac65541159a9e0d2408a8f0b1532090c6c98d4908e212342598cab1a72))))) (q (q (q (ReplayFast.packedGroup 6 0xabc05f818d17b60774687859712b90b9e0198cd918de00cc6a781c301021f04165cd0f035206ac5908a9f1a9109ce28689fe849f13142e6805f0a3d0766264850d127900ce040803312860d420b1c46f08e2058c0cb411d86963422019c08100662b5c0ec870d0066020456b811d19aa352c204860b049e076c1618d2c849f029c12787d4823b02040198ad7023a07662648197001625940c18f230c050476040803315ae0b9c0ec816d0e1a0d34204860b023a3ccc0cb800b030611c425983170b5200e20ecc08100662b5c386835305f50476120870d15ae364c1af831d091e11bc25b8183030201240fe896103b20b2c08e82730da213521a9ca9908de3baa173c16d098a12a428285cd1e1e002c02f805d1a1a03ac376403385ce335406480bf01962c745eb8d3d08ca00cc04080cb1a7a11940648b1d017e2f5c02884c9032e34f4491834906a6350c18f83a10d521a7431a83eb1a6a364c634802f035a01a2019c051010634f46a581dd06f202c432486ab0d2a0e7c1ce8b6f061e0c6c1a480331a850e3e2c78f2a85cf020417384c90196065c491834f8992065c278841d0a590b9e040834f019202fc065870d05ce0abc02284090a9e0634305803885cf0e3c1d184b509260b9c18f837908ca268c539898a877b119424d434f81020d3c1a9c6cf019613aa1a7c70d13920204367838f096a032c17385cd06f2119449589a28697047460843178a9e155c18b432d863a119c1f541d983b22e0217dcac903922c02165c59b1d2607660e48cc080d701ac69c40c1960e00da040c1d90102353c5ce80c102f231bc3e081c919b2152c01689150cd21d120bcc1cf0f8104f60298c9681830204655859f164204f478580c0827b02046f240c188d6352204fc13d182902060408b07013e05e4040409f81022c1c04f80cd010207641658d9315320dd41a984b30a9e0302165c35b1496088427384ed06560bec1ba80c082f30b1c3bc409f81020d3c1de808103b20d2c196870d03920b2c5838933068a27fc02687e902f2027c0c584b30a750ef62678081069f2454417834f160e1dc21a7c5330e890bf654c8f0b0919020617e80cd0102026c01b81d9099e0d2c05382dd058604f43f4818b19262bcc5f681af00923c54651432d994a2c740d18d0881030cb40ec8d930102115425085f08103153c1968f250aba12cc54c8d930e1a0764040434b96c62e040d18ac8810315641e781b901320202196c24503b21c3417e80c7019a0d2c26784ff122a20bc196815b0a5a037444e42fd8aaa00dc0ec82fd1b260dd41a9850a85fb2b5c263870d01360bf41ba872b099e13b425c80c30ba20ef41bc89a713450bf61a5850b06a6026417e834e8ab326744cb8615134115562a781d90aaa364c25983d706ea0d4c54c812515b21fca2aac1d90e1a2b5c1a585030bda131c27f832d0186133c4208ee489ff23e427f8954898f140c296893d0e52131a2a5c1811b3a11c438c44b989720d6a2a0c4270b4912862138e2c85fb0bf425044b99cda133a24cc4291c7d124606184ce869f12e46f38491033e31a41a78b5289232c741a78ac8891b12cc2d4444d8a120c4a165cc8f1982068c580424f8a9e157479241d983b220e41278cab1aa202fc0658bdb1a82140c0f183790716255a127c1d9107213f405f80cb019239642818471071609c426788f9006e2454487824f048a0e54486424588aa1dca0ecc0bf019207646a78cab19b22f6c590824518de27246c98d49091e069c75a86a6848b070c22641d98192032c05f870d048a272402282af031a153c01c853b009a1dc40ec818b05961fa2122c245091a12642328915033e12444ac453b994a328c6c68ca88a6f328468281a51a75147e02e86ec8a1b24cc4b2450b9342265c309899e810326fc04081a316c513fe1ad84cf019a0bf417d84ec89fb20e44ff44fb8c161f12275c4eb09e3132475c8965032e0b2c2c7805f0c0e10dc27d8b6889db16dc68244eb897e14b4294860309fa38642a544b989722c62263c4c70711135e6508cd103ae34fa267c4cf1e5e324a267c4cf033e294462944cf95ca0674584441d867a3ab21adc35b083a341c0ce8c66897b314c0cf8c92897331940cf8ca0896b31ac0e18cd6892b002c2378196849f093c6504493892a2b921a6cd4319a607245ca4319863234cc18f8b1685f70bec69a82fb069907660ec849286330c6418d8b1a89432d4c0d08b94893734ec63281ad163107660ec8bc303a62f220ecc1df03b2323a24ccae5163a12560e18b0089272f3c64e81d51999124661d8c2903aa2ef220ec41d06b512361738d3c886710cc22dcc6715ca06bc6294433886606a40d58b1a8867341c0d68b088847351466981dd17a910760d281a118a510260ca819308de002c0c1435385f634f41a98b96869b0d345cb435f9a6a2e440e48cce82cf0d7c0b343bd97ae2cec0e78bbc86a3064c0ca801514850cb61968351039e352c0f18bd686970d2c6524245848a32921d1cc670386334a1afc35f0342069c572438f977a070c5e4436596022c7c0ee8ad286bf319c58d819f19450d6e6518c290356324a1a9c34d1a690d4663581e317790d2e5b181cf18510cb65cc81e316750ca669e8c65039e2e4a17dca8b069e0d2c5c842e988ca25620bbc177194e323c0ee8bc282ef0ba40bb81d717b1) (q (ReplayFast.packedGroup 6 0xbea019c4f902c6368c28b802f88aa0112016c00317b600b46a881dd11f100b619a802b800632ac59080010066352401a8d5100562f6c7558cd91b9e0e6c0d38003005a000424f85f701ca31bc04c8d9300d500ae0d3805300063b3c015866f1a8218dc18f802e806b000c59081a700a600b400080351d5633640638d41063e1f0401780bf0c662e7434d81c101320fac1818c6e806b000c59081a70976014c0008bdb006a350418f802f0c620ce46af8cd91e2e033a01ac00315462a8400080cb173a127c01a81df03aa34bc66c8063058e0d842f9403580062c840d380530002089c270866f061e3ad4323835d01620ddc1d5403380062c84655802d0002128c0198eab19b200d46a880bf173a17dc63781830092027a01ac0010946138c19340338002128c0018cab16422f6c0198d51006a35042cf837903c6014c00180011db219bc31b8647005e02c418d8083093e34e466c8551173900d6001859f0057000c000802d01962e74015849f03c6014c76c866f0c6e191c0c68064806700042518da9006635f43704033897e09ba017c0030002325c0348b9d005e3c4c63740038006030c02080350066000c3678eb91df2182c02e4041806a000c01986cf1d720d0c02c80330006125c26584cd1d723be400086cf00b616bc2d485db0bce35ec0638b27017a15c430640358066000c0008029892e11e425785171d16102424b84af030600347898d9300b618345368f310179000e00080330006032c064807d006a3c4c19680290082016202ec433006d016621983ce808300040198003065a032c064807d006a3c4c0208d790e0a0d52020c5931e2e3c4c0cc8195104a1c7c30683490082126c1de83191315010647c842302ee0d9201ac16d098a128c2e684e503e2017c2a3830106ce2ed428d4003867a00cc0008003005302bc230860b09f60d0c0ca8427087611bc0f04003867a00cc000870d000607c401c83cf0faa00a44a683508053108c59a81af03560d941a98c3d177a077461d4003867a2874019800105ce00a401a8003014e00dc28b8b3508f2217c0cb83650016017c02e81a9035e060c5148a2b0dda319a014c16d09f204540d98503012601b2001c03306960cf400082e70b261c3401a87050b0e000c61e834d049e35e42d7817908260d5402c8eeb019a01ec30688ab010200a4020834914be0b921aac43301410d36515842d14b90d2e3e88dfb1e4900d6386833d006600040ca8f0f13be1024265860d086616bc47c841300690d0e1c78708867b00cc19ac001065b1324279852912ca09bc6e884f1074a146a195c4c90c5225920bbc32d05ca34da036c2e70b5236ec28b85e702ee16ba01ac34906ca100461e81790b360cb4172835d06ae22ac1c58991063e26242d4806d06f21f5c01a42e597a20774667428b843a22aa139c91b1ba908764ca898b132e0e4c4d1403393e600ca0bbc5db0eed059e732897681433a5c48a40338142000401984f302ee0a2c7558383018602fc10e816704e61c32145c001006613cc296852906161bf4306421d895e0cd428b41d999a60704633417780020c9c01940a1800200cc1e78039138613cc2968529061618341d2833d07123a740618a6d1b26059a03ec2e305ca25ba019c9ff0065011627c80a080670114019800100fa18941ad803680fb00cc0008eab143a011427c816f138e01f41ad83ce80fb0b9c03e85a8808b00cc0008045094613e42874045808a0004251803309f21f4c28b84550192033428185c106da39b4195855b09cd01160228001094600cc27c816f1d561f4c28b8a1d08aa0ba424584df02ee0d5426782dd11f207641458a451412078c54d41d99dc22a720bbc001006613e428b8e590a0606cc3b0854d001a0bfa050c5bd0e7d0116000803309f23aac3e98045019e0ea4273404580023c5c019c033000219ec02280010066028410e81d9000200cc257803703063a2c053804901da05dc0638ad90c5614da10ec1d9000200cc257851b0e1e060c28b8479165632dc05381770cd2172a0ecc0450066000419a800100663c4c02284af0e1e060c6c9855d009237a4375821d018e05dc0ec8958843b1c3c2ae821d0c1a2cac209854707e237fa19acdfb1d15087622a84c10a9902862578461015e186471b842708760782026cb4317220ee45cd4045800200cc257816b0cf60114063862703063a2c005800d009203b40268e87059a02f410e84f7067a1462026c7d509ae2b643154045800200cc33d84af02d628740bb8f131b26013402287d50e1202841f887ed066a033c2888343075508761c3821d06163952001c0030c5a27b2174c5530c5d0b9e2558eda806700cc38688f902ee02fc06382739156119448a417998ce2e540e08cd2806700cc0bc41d98fc2057c42641798e1a133c040c0c9019a0ba44554045894620ec3ea84790442145a019c49102ed000604080010486020400081d9010200040198c6f1a9e3544139804511f22484291890f05ce05e45ce42e78eb2140c065838a8597073c5ce418d82b202b2022c03318de0b2c040400185ce00cc66c8d4f15462a8404080450992065c18b8d49031a07245ce800112450116040803305ce01140c6c18d0f810c5e25482fb849e3c3a0c6cd0f0fa235240d78b2115320bf42598597129101166a88d4f19b207245ce89c9008a) (ReplayFast.packedGroup 6 0xaa166c2c30b0e042c12c840f0b5a131416683b711a9089645682c314ea079c11283b982ea2272112c8ad0546113c383867f15220892160c819186e042c049840f0b0e0ebc41f8857109a222c15182c10b6a0ee429f87330e0236842fe829510ee01c4161845f032e09621dcc5871c7616b4085823505b209621dbc53d08d1040e419881d111a219c428810310e10ed6133825b0f39098e131885304d22192131c25b04c621621d2c87706f621b21d1c45d0fd10e8622886a4873f25643f48335122903f6087844311160e7c44485ef07f616d407e857f0fd10e7e1c8899505e602d46ea439d85f2238a1cdc80100be1ea21cbc44101bd0e56205826b14090d3664d8afd035230d204fc09f06990e4e1c9826904b6232a1c9c8b904c623021adc35b12e6096c4c0438f90b602c44ba43878aea16ba1c1c4bd16110dde1bb81a3035232e42e78c3486ef2bf459b819d0b9e2bc21b7c19d15e10d966418d2503522cda1afc2c515790d7614f813086b709a44b343579dae3b5447e812486ab170c325829886a72f345e2819d17810d364ba83b512e5040e0818ab486170e241c5830b12790d2e3728e24864f1e8c444884d064e1fa21a1c47303f50cf600180d6866b1b6415e86851bd90cb616082bf108d0c9e36c82bd0d061c4c70142a591fe0a940be4317922e017c41842bb872e2122036c8ff120601b4416423f920225da047c587011d08f611f823d0456107a128c2c305620b744e7862081270b0c0f9825105760ebc2b18093062e08ea192c2691a490c7e230810b0836163c35942f9864a23ba0a2c2c311bd02c60a280b1063e0be2192c61511d50c7e159831b863e000a17cc0b100be0be4583830382b623b430b88ea85f302c40eac05f031b056c0c688ec828b0754099c05f02b622fa058c15b028a17bc058813305f201b43f442f980be23aa099c1d505f102c60a281d50bde017c16180b1049a208418182b3129a050c27384e9117e038409982a1115904ce6338c0f1a0e080441b821919e2351c0fb8d4d0266177c7448dd5037a24bc58d81a90f810c0e058814503aa17bc1fd805f09ba0be447685d511de24cc168841b09920b6c72588fd032d0be602f88be828b07542f7805f06060acc30f8325028a105c53882e90326050c45f80e106360c9c15087c105f22292193c61f182a35c4776431b915222641508de4828b075418d81d50606187c159805f028a0a842d3431b80be0c6a192ca1706072c1c0ea85ef00be23bc02f88ed07f6017c2ea88be85ef150c19241d583aa043c0ad82b100be0c0c47588ef0fd222dc16385c3068a23b444e8a8505ee22b2181c6ef00be273c3df41d5821e017c0ea861514c907560ad81d483eb0ac40fa41d5821e0c0c02f80b10fd223ac44e88b7057a098c0c5832700e6064c0ea8c3e864f13a42738d2505b23442181c6ef0161043e0ad810e849f105c127410f960e017c087818d064e02c20c6c61311dd043e2f7805f021e06341818327864e105c3a8824f11d90c9e3aa855d048d0c0e20b880f160e017c3f488ef14e20fec02f84470b6a15fc45b82bd0bf603f438887170722136c59686c301da017c3a8874f004e16d422388ad054e100c39985d711aa14fc2838a0306820dbc1ba80d90605063602f881a821f0b0c6ca810f031a0ac40f982930dfe090c0da80f704710c96357813f00d50c7e150870c8637057c3d8424f849e1fda058c05f01610bce23e84830a52189a166c3991979091e0b8816b04750556083815501da23ea02fcdcd00bd089e00580170189075616c8c9a82230b64059409f92f2185c4bb408f813e096202fc15f164e0c6c04781d5059a1f24299805f01ba089c3f48803100a25a437c405f964e0c6c04781d5059a1f2408685330b86118c04081370676372c08883e307d2017c2f780f909ba03841798c090fd230641238bee80bf11446c1805f1cfd089e11387f28637023c3f24319885236f2187c569117a0c0e6c9823e800b0b34002430180060a9c386408f83aa0b3415880058676023c00242f784c6062c1538c9285e70edc3fc4131856204c20ccc56503310b961588b0a85770ac457a423d856208f211fc2b1047d08ee158823a84730ac411c40d18562034215bc2b102f50aae158817e81d70ac407540c5818a03d2154c3e708b1093e30f82b6823f0ac408f412f8b8e04ba11ac7c31e1d089e1ca87f483e30ac472841d5964e1fa406e82c51742057c29688070fc21f343fa85231959000e307800283330bdc45e4057820e015a0c6c10b1b2905e605d891d07e615da0bbcb79039e311a0a3c8c702b21f9a08ac15f101500b62da86130d6200b2072cecd103102c60ad881a815f0414735409f875e103c35940938ac6103c37b4083810608d43d3408382be0aaa03dc0f100f5020605d891d07e6055203dc45105e501b62be8be080d718443c9406985fe0aea015c50911a900a6014802a80cb0ebc0a3405f94de14aa02ec0f910ae1e8c154887c80b7148c6894059958e24c457f4041909e223c2918878806b0fcc2dd402d8892150c1ff8702805300a40e181c1175900ae6718b77039e3112014cc8503922d72000c02b00062a8c55080010066336401686cf005231bc4a780bf173a07043e0402d800600045508aa3005600cc66c802d00062c84192802b00062a8c55080010946))) (q (ReplayFast.packedGroup 6 0xac406b4133856204ca095c9a90ff5030615982d7025606140608778830b061409582b303220bb40c68b07060602720c6c18d013506460f18175030a04ac16d82b31d46316c12d82670376026c0c68190837724cc3f441918566078c01c87fb011e1fa20c2c12b05b60b5c1598ea303c60dfc56a809b006e017c0ba82ed0ff6099c62d412b802604ac75181bb05b60b5c158801103c6032453180cd0186061419781750082028449989f10b12006403c807507e21d1c6b8821d0c960e24281874c82573a8c0dd82db05ae0acc0f18191017e39c40958175191231845e082ed04b6052c09388c5126e23320ddc2db05ae078c6ab843518ee070c13e8cdc83230b6c158829f03c606140ba819102560dfc0dd880c825702845ff89f1008304ac020878283230b6c16b81e30d2609f421a418585b60acc0f18a3b1ab228f4281827d050a0a0c21e80e30e820f2422b402597ee07045a440238b520b9c77f8dc2803f332c69481c9171900460c28013004a122424280230022007c23b82d703221fa40f1802505ae1d6c0b5816d02e205d412d8c550492309a012cb71030a05bc0b5817105b207bc1238025042207fc628424786361cda0f7c16b02e2000c6378cf70402287a0ebc2d903ad0616396876300be0ec2099c97b12e1035e4b880b98266215a05bc30d01721cc2049c9711b9a22fc0ad8856803300640388015024901be42d81ef1186017c4ba401580260054113402583c6318450f81bf19950086009855d048e093c009855d0c3e1dec65784a30562091c5da80b1056215742a782e70b020c6443f81270f460ac40ae881917520b14790401380260d14135401b8542035a009c2d1051e004c4b1801a8027004c0f182f7090611d428e8e990f0e1cd43ba82a70a1202646028bae8037004c05b82e3123a1c6a009c013004a008400d806f0e7a017c0ad875680df1ce416880b705c2120c23a806f1d32114428b836a80df0b44241847500de1144134406f80be078c15380930026120c23a851d00de0614158815b089a1d22037c05f03c60a9c22282f3080a0bdc12b82b102b601bc3a487430afa097c12942f7851e1c9417b877f0f1e18541a2879085ef0bcc30b877e85e70a3c3c642d18e7202c43bf42b5858a1e52147cb0704d70bcc063875e84d3145c6d94257890600840de8237925e078a10fc26b0a8a1b7a0fbc10b08360e0412c41f598aa087c68a41f3833a328a0f1c94503c620fc02f88ac83c7056c41f41dd857e0bda0ebcee703ae32240e38c4683af06fc0e68ce48157042c20883af08be164423d83d108a61f741598dd11b9a049c7208de30186032405582571dfa0962055c52d13aa075c3cc8ee1142225644d180ab11c5075e3e08797142107560ea8c2503ba2eda0eac1e303ae2ee2051c0a3068217b2003c8bb165219f400341bb80be035a0dacf111479049e04180931ba2285c0dc805f02b60be207bcb4d16d606ac5b940938106183c049893303a9024e041860f1266026a041c09300820d14041822501622222041c04101260d14593808280830b0c0dd804101ee1bbc6f782e50dfe24a411b82b50ace06d40c140f780820b0c0dd82b31d223a2c297854b1cf901060dd85bd0586010437781f305ca1bfc0fa8239047615a40da80f6808306ec020894c818b0c44273823f06c90106020807d964e30da020c0410162215c41f80410bde02c40dd82b30586042c1688b71024e01f45ff812504aa096441b81f71e6606d4062407d82162dc42de807100ea030c066807d0c960a5c0fb80fb025208242f0828e824f16f41498e7d053207dc21c81270192313a093c10b125e177c10480d911fa03ec03a804b17fe09640cb860d06da0e442368886808306ec15982c305a20934273810b16e216f459383af0822114c0938a711c82030c06680c900fa192c14c8503098e0c2c21e831f00821e6449d8ab08083139c44580411dc225444f28269150d0c7e273831f12762a5c0a089f6863f139c3cc8ee102b622fc274817514610b4650b81bb81262c9c04186ef049a024c2c58b27011e18840dd815b111106ee27388c3114223c42748324811f1bbc0a1824d02160b0c2c38295103e023c12c80cd01921084215885f037605a416d87aa851f140c14787768127024c02e85c9013601740498b270c263a52049c05d0c1e24ca02ecb270b92024c18f8b07139e137405882d100b90d5e2e183571c110b4618f841b0126273c1ab82d0863f0c7c61b43b9946a128c52b431f849a024c2f785c901620b0c377881f09ba0b342e4862102860ee202ec05d110d0b362a1854910b1024e5938092846f364c11b42c1855a1a82049c093186d07e62288b388127024c1d785c9082207e41268dbf09ce1f0449d831f0c4220fc692815b115e09a445341f9812617241d784111b7e0c7c310810b025203a412684e70286049c72082c1058607e441080c3019a032417986e3059a0ee444389e50a8a355442e884510250ee6273882f191634ac0d58d68859b18845378a331d0215bc2588529065e1d741c28994858317246df8093044a1884126814309ce056c27488bf0772320a0e7cc8b1ad6073c5d8422588220ebc18f4093964e30dc51f82c102b6024c51f82c10586161c0858259081e111447788bf115a0a8c112853f0b5a131412688d1059a1afc59685d7076e) (q (ReplayFast.packedGroup 6 0x10f45d38095046d038610481fd040e35c42e280d107de0fa42fa820903fa081c35b8d7081a3004c00882890c96042422540c583ea08541088c74810f021c5128a8d041a29ea043c087112a28da043c201043229fa042c4170b59018e0d48b0480bb043459381fb05a5008e1d185ee802b0ac474582b9056200546da82db00460a7c0c28741044635c4093893302fa21fa012c025056217bc166838e804b0ac414f80b102fa16846e48972802b0b6c0118a350572007c0f182b1075e11440128015141e275c03185170bba0ab427c81b50bea0174374808507ea196a042c27f11e60b6c07182b1026e0eca02ec2b1055a078c16d81b5003e0bd44eb83af07be0f841f1840f07820c84111823f010900560098521004a007c22882db0046078c158801100ba12b41e1804b0a2e13e40da806501a6005409d802680bb009400f845105ae28d415c82b10022005402e8087032e031c1b6842b086e10e4032829d13f235c2042cbab190607046704047875e28d415c84ab1d020f1402381e080bb1484012801f08a20b5c16d8023146a0ae41588011002a39c40cb805d1d0202141e284f705de0db432d80cd0df609a4050405d8562004400a801f08a20b5c16d8dad0eda0f341d089f916fa35c402e408789f20a0c14285031c2e244a012c0bf1e2e0092031c4510e763a041ea4025803e0d9c1ac836308a20b6c51a802509e625fc6d683df07c20e244f88526804b0ac473a801f06ce114416d80230572009474083cd07aa0e8402180f501aa032402ec74101890096009801f06c6340c1b38451075e0b5c16d8023146a0ae4158801105ce103c3b689270bba39dc6c38087085e2aec5558aaf142a0a740a583790fb6236c02e88d6804728d415c801f0562183c01282e704ae145c27984f509f2008c0688db500c6038416b80bf010e044405340878026010c228801110e6021c1134111942629841168a0c81c3007c15c82b1004636d4228860f004a0b9c28b84f700c60f2c1b68257081e0b0427c84f3026628d40f18011006e05d417780cd002a031c0538da7032e07544a040c19ce214c40a6841880c7183c01282e704ae026c15c82b1004636d4207801f08a20b040998a3503c6275c30780370cb605d43ec87470255011e1f6865a8047183c01282e704ae029c30780250b520b9c12b81330562008c023870f0415011e307802505ce145c27c84f504ae04cc51a85211bd216a400f82b100c60f84090827b02720302011c0130c1e00940238a350572007c158801104fe008c57d8d71028a03e2011c013003e00941d380230c1e011c173851709ee13d427982570266078c158801104ee09fc04d85ef01c206ec088836905521ddc2d541bb8e1e16a2088c11103b62f944218219183104465a381c117cd008e009860f004a011c173851709f213d412b8133146a0ae400f82b10022026c0888afb0bde038409080231ae207ec5f98bf7001e08647338bdc82430b5c14e41119bd216a400f82b104f609fc09c88a30a42018c1f080c18222012c1db80fa80c72b2c71d80f8808f0f741f685aa804b018c02380c10072118415882b91d02027c307801f03c627c44ff89330b860b1c04e83e107ea0f9c2798517095a04446b8827f07a61a1c2f780b101c206ec0124063813e030401c846105620ae4740860f003e27c44ff827d07ce082c0318451048d011e01c8a350242183c4f889ff07ce011a090c0c100720ac415c8e81013e183c4f889ff1266170c163809d07c20fd42798517095a04446b883d30bde02c407081bb17d10446158829d041610a409c8dad01f6048407c40c18072183c257851709e627fa023c461003e386c03189f11b160d841f880b4806b032c06483331b26032c0648a25144e00d400980cb18ae032419983df0e3e316c20980bf1776011c703816d04d603045398c5d06f21fd44d189a502ba165408888d88183078c41c8c39038e314c16d834f018100d601a833684d70324157826b144a289c25282fa84d7032c19984b104e205b4023826b187202241a881bd08f212040cb8017061219d4412840d1bde15ca135c01303c6032c19984b104e202fc5dd816d008e071c62982db05ae31846c38c5508ca052c4714269869a09a40d1836e84d32c4c0cf8c6084af004c51a8517090a13cc2df424f85b20b5c0f1824f04a7094c0df840684a731bc0e28b5e849309246378b5f03a23222124c2490596353a124c1cd0491093e16c82d703c62de462381cb106909260e58bae812331ec0e58ba4805700ac476401f81820ac42a582b1018202440f182b3003e050c404401f83c60acc04882ed024e1fa412482db0562030438785a9056e0614751811702be097404e8a071b72007a124c2330181024606082330121061e0098011058e3724519834a812309240c28ea3012209dc0f74091856609240c3860f030a0ac406082ad1d4607bc15b828104fe0494505812b0f4611844998e2513fe0dfc6cd83e10f720f4c2f780b101220f6c3ff424995660302123c8371c3507be0f7824719d2083c693424783de086c1018cfa830f06140608ea305b634a40c38c21043608cc6b5418785660ac414f83d7030e1f8c6b584731ace16a4102859919fa35c4499812702fa22020f7cc1f17fa081460341bb935a29a204fc2b1013d0646158818d912e208a060c0c1030b) (ReplayFast.packedGroup 6 0x4c1aa4047818601d403c8071019a032400381e305ba011c025808f1b262a640bd817d096603ac458854f08ae024403484e70426261c6708bab038a3522048c01302de140c32582c7051a0c2c01c843d043a2ab2047c4e70492279c001802908ca023626989ae809701e402384e7019a001c16e8075019219ec025808f012228d477580971c2e05a422885ef011a06cc1638287003a00e4103823b1bca08fc03780fb1ad2251c166408d8096001c06482dd008e19ec04880970a2e0234127409789f201a412740918026023c025867b00f2011c27380cd000e0b7403a80710192078c22a854d154e08a41e885b90022024c6b981750156064c50d8045049e000c18d812304c63162047c04b0cf6011c066800705ba03240f18425086210ac21c85030682093c4558465011a07842c0877d0026001c16e80c9049e011c6ea81050dc61f1c00380930ae60c6c29a89f1037102362898069858e00e2025c013000e291c35b851b0c1a012c27b8e8d0b01012e33d80cd000e0b7406180790192012c2558069050e08ec103809280d3001c06682dd018601e406481e3115608741c582c70c05012e0f186e11b4601a2023c0cd018601d403c80c9000e078c17e804b05ce011c28c86e11b4613dc034c38b0515011e009800700f201d4066804b05ce105c06480470772295c22a847f18462a9c52c8431085602bc6ea4047800e01e403a80cd0096105c06180c90b5216bc1fa87470fae01a474f8b4508a2346c02340698b5235e420b85af0e8e1f6c1f683e705ce01d403c808d084a10e4281829b00d1023600985a900f2105c2d787470fae0b9c2a6836d0a2e0e1c24284f9101e09ca025c2fd0186033406481e3049224bc0018503160e0c2c014821d02fa0dc400b8451033500a604881cd03a22d5a00bc0cd019205f41b884511cd9001e00982b1003e0b6c0088143000e009406480cd00f201d40618017082e00a40a6817d045239b425384510646295c1b88bf90b0a10ac08283f680530b6c1588143000e009400b841700f2007c2d485af0e8e1f5c0be85e900290096134823506ca00940d581ad162500966f98c60802f053400980c3019a032400382b10286004416d801f05ae078c00b8dd517f2028c48d845109ba09f40e787410049005e009801f019a03242a0817d0562050c003801105ae01d405980c300f20b6c0f1801d020a1b8c71e82ff0bd6073c23784710f5a3bac0de835302961a4a003c0130562050c00882db003e0b5c0a68029000e0324066807900ea030c0be85410932005c025801d0dc638f417f808d0bd611c43a38039037a03543a6404b802601d415880111baa2fe4051891b08a2027c26e827d01f6082a00bc01307ea0414046845117f1001e014814d0562050c16d801f05ae078c5ff8125000e005c0828109011e004c1588011086e10ec2a084a1018e012c0138285012d005e0f182b105ae007c16d8143029a00a4003812517fe04b42088017011e1a44250408f8c0e0acc01c40178052376427381e305620b5c00f82db02860534003812517fe005c00e810d01aa09540c9808f0c0e059c06c86b4811f078c28085c301b21a2a046c54106ea181c71e8144800f004c0928bff0022032c60b8e890032310c08282551bb2064c273800708ca0d6c35a80d68053004c1588011003e105c53880290192280c082812c8053053415982db003e0b5c15881e30052109c2148451011e02341ba80bd00f201d4736819b9c7a16a205ec41717fe04940968e3b020a194a046c417019a0ea437d81250cb638ec3ed883708f22a52014c14d05b6007c01484370a82128479680cd0df604943eb8e3a8053004c00f82db029a066c55282b3082e29c416b82b1002202340a181e30b06029c099852d02ea06d41b8850306821a4c01480bd03ca076c5dc41b594e20ac40a181e3019a031c0968e4107d20fbc0c9873f03aa00a20cdc41708f20cfc79683710df6196a0bec0c914b505361598014828b17ac01c4123847e0a84083c9e5110d03d641d89e309ce0c1c1b38363125903661e781b901ea0e72068c15b003503161f983e31c21008e091820903fa081c6b880230c5e0ae2036c2630d69008e10480d1008600340fe82071ae212043078023037a093a020c01b10fd008e10481fd01a20f8c02582071ae200f409182b91d7e03e4083861b0c3e183c23d80d907ea0fbc1f48b6d10760104011826301620d6a011c5ef03fa1f3c011806c8083078c06286b50081048e10480d103fa081c02182371ae2003478c40c5818a3402081c263072603d60ad835a803707f400d40d183fa082410380d501a203d2071c1cd03a22d42070ce1b046d034610481fd040e35c406a80e101a20f8c07d8ebf07421452068c01301c2038c0fe80110412081c6b885c501a203540848027012a11441f18ebf0ece048c08383f505da040c09cc60f1c7604864f880388207004c0fe80110412081c06a80271ae217140818089053204460eb81e28207004c10481fd040e35c423d819b0ece004406a8027046e0a1c0f187e90056056c081888b057e03144178b1514a23402081c23703c600ac0ad828708e61f2429c81e3060a138c08189ef13cd038e00981fd0022082410380d5021220dc01340e1802607f40088209040e035408480271ae2171406880e1078e025600983ef07d2)))) (q (q (ReplayFast.packedGroup 6 0x11e01980030056252c09287bd006a011c1df860d13c624e40ca804a808f000c015803f01d6115402280468097023c57b4047802600ac00181250066183c22a80070b8208bc14d804709ce299c03982f0808f11542888033000600ac003860f05ba252c00087bd01d600d40f18a55011e2bdc025832b03263be404f804f00c5000e01a80330c1e00ac003800301260c6c0dc893303c60884795806c800700cc0038002806b23dc019860f0056001c0c184af09662ffc2a78138806700ac003804701d603b43de812501ce00cc2738a67046a10546ec807307d20fcc0378f15005f00d40178a5115ca0674579402f949e078c02a81a903462d2c0e881c5186600bc6124055949e078c02a81cb03a20714576802f15c10156560819d158500d60f1838301c6015401a8ac680df004c0658a030e5d01560f180e3006a2d440cf8b60806b293c0f181cb038a316c61c802f93c600bc6d7403380aa0b6402380eb0056001c0f1806f0106023404881a7035a116c62a8a25184e05b40aa803516a2038c0e28a2d006630e201ac0bf006a2dd45dd409195c62c240df81cb039a2bfc5638f1714590236041806f00aa0b6402380eb0056001c0f18ae7035e06ac0d289c515ca2b7c0b68155011a2bb40198ae1038a2b0405f80cb15a2381c5ba408d800e00ac57281e3038e2b843778350810701bc01580470f7a364c49c808e80df011c076802b000e078c0378af7030611c42578083011a068c6918d0703a2071c5c38e59198902365998b1b03a2071c5668e591609020e6518cb503a2071c5b38e59192101be02a82d90056011c0928bff01d6001c0f1806f010602340ca83511df2064c4b2846f08f201fc02785190a2e1154025809f00c7032c04881bf00c63312048cc41177e320438a8c7880c706fc031408d8dde011a041cd070106319a03fc07f18fe06fc66f407f839a071c620406f84563bd42044055808e03b4015800703c600940c1846f095e12a402a8d491ace34940e383770486338202ac047005600946c980ed030612a449c87bd011d011e02a80470056001c0f18143004a01bc22d817500fe341c041c1a9163501fe0a18083047d015602380130056001c000812517fe0b640bf80110032015460b8a031886041412a8dd90326139c047809080ab004c003802b00020064092801105b2010c059817f124a1044720819302060e0a023c055008e00ac0f1807f0246020e0158125000e093449c8e071bb20ea42d8802301ad01fe0f18d931b3e1b1449f812280ab00ac00381e30e1e139c02a806f04a609244f183a90126033c0ba8eab188d01be273824d149e03fc387802b000e078c16c81251bb235c41f483ef00de24bc34f8503037a033c4ed813b1bbe0a5c1d483470b7a1882037c70f000e36bc2ef802301250156273824d149e03fc387802b000e03d472c8111024a35c414940478056001c0f1804700aa01bc0bf8c8280df05cc0e68e9b1e2e359a02ac02b03c6050c02a81bf039a01bc0d48a2d1e2e3312037cb331e2e2c1202ac01300220b640158125008602cc0a18bff017e31646388bbf02960e4c0858e4104aa1044621404783c6050c4ec89e7013e07140e58c4115d628bc62c8033034630c2001c1e300060274150830100dd00ae00380c9019a01e403a80c3008e00ac03f80550cf60b643078097011a028c04189de8147078c05180ad039602aa056c0ad034a2edc615814b1b9a13a2056cb510282041a04bc61f0c3a28d477580a3012e02ac5a881a5169502ae0d581a116c1028e05181ab1375028e61481a518a5025e0f18141038a072c04b8c2f176e309424e84f9160630b204bc013034a315c62a8c39177605bc281830b0296077c05982bb1169015633d82d900aa025a03fc02b008e01e4273861f0771015633d811703c6027c05180910282072c6388c31177e077c02a814b00fe02b40b081ed0c89028e0f189df1dd628d422a80ab14b22a9c0d9842b0096076204fcb9516b22e1c4fa89f7037e067407b803316cd025e28d860d0c3e179441d8eeb143602440258b59170e06745b340919a0e07cc633404b83c607140e58c41145e0112015c013008e0b6430780c300ea01e406680c9000e078c015892f02de140c0598029009605f42a084990bda0dc400b843f08a2279c71e82ff0bde11c42398163075a06f40fb8297003a07ec047861d010a0c2c2bc87e90122262c47189b313620ff418a83d88123043c15d83a51115023e08380b10119012e00981e3000e0324066802b005224bc281816f0f56011c16c80c300ea01e4038821d06160e2c1c4861b160e390c2ff83df07e60f940fb84e70c9610f409489e7052e261c3ed804b0ece08fc5a284568097078c17689ef0732264a014c029065100ae009804705b2183c061807500f20334064800703c605ac6c98a9902f63c2c059817d08de12cc4588eeb0096105c30f861d1442203c37b860307e20e1410e808f01220bb4015888b065a03f2048cd611966069468f408f821e0bb469e81411749012e0098a9908de3bac2598d9302f622c4064847102fa011c16c807502d63c2c061807900e20334003804b0dde192c047862108ae170c344815713b9023e28185ef1b26078c74785bd0616055c10e89eb00d2261c083809901622ae45b240699a7607445d1404b809639f471c404b8c42) (q (ReplayFast.packedGroup 6 0x26cc001812b060204cc59382c501ba1fa429689a3014e0af412e805a802726cc00187fb122a078c00d801304c200641cf835d11c60b24089870511262af406380bf0932161c51a8efa803326d44ba88e7059e260a009c01311ce256c59382c5174230fc4c1401383c60a9c1ae839f1a1e287c31088210b0e238c00981130e0a224c0528259092e031c51a8498802f000c0f18593003a00940118017056200ac308802d0c4200643db881711360a9c1368d0e803321fc2c9802d004a00ac00b800304a2078c153861102b21f9c3e582bf03ba006403585ef0de214fc55a83cd0fdd00b6012802b002e18442c980030c4207c41cf87fa8057005c158859306be220c0018f048027004c4f04027802602ca00bc027004a164c0f18017110625d401c801a802f000c0f18611002e1e8442a8395057a212a013c02503c6009c308801710aa009401386110082078a013c00311061ffc4c18b2704e9008e013801d00560b1400981e30006009402f807d0046004430a857b010202cc016885b0f4e21ec1cb83bb1ce217bc1f188510152114417a86f5057a0df40628870805b078c001802500be01f4011802d0f36151412f82a31c1900b601285b5021a078c001805f00fa008c2bd859304ca2af414f802d0dbe0eec2f7853f07c608c2011c57b0f3a219c01188528057009c2c982b106bd00a65ad8d59038605da013c003186d008e2da8022804b00944db889100060452012c025110a164c01c802700260d740f182a70f12000c4008621000200f40ac83f911d1009e012888503c60a9c2c9803906ba000c4008621182a046c6874025800600941cd8e68804b057c445401d932e00740af887480470a8c10f401d80061fc43cf805f02b61ed200ccda11bda051a00bc35d054e0cf2003c86d10fe221c445887708821bcc1bd40038006245400380030055001e009800700060f440498033026a00bc1a28761079e078c068889c800f000c4178013004a104400b803300ae001c00180371d7a00641ae82a50e962af200cc013004a00cc208801700ae000c3a24017800620bc0138013000620bc1d7841114e200cc4e5864b002e146c0fc845100323b840f04017939600cc2088a71002d0066009845101de10445388c170c96005c00a80651d963b7c4fd401785ae005a003c2c7003a007c28d81e30b862dc40118a85000e03b400b810900e629c40388923016e0f7c1f08125075608740308e4500521ca41158292800f007400f8b710a36050c00c8007001a01d455b8bff008600fa00ec2c7003a008e11289cf06ae106a00ec2c7006a0b6c5b885c3150a00740768023002e0424538807107be0f840308e45018e02fc39484990531008e16385c3150a28d40118a7100e202dc1f0826f1c89008e009801d01da0b1c01a82db16e2000c3258e490a2e01ec011401d806a0b6c2e182c70286006402382b90fd606cc00e813b10d1011e1638b71000e003403a80a517fe00fe0708e44806b000c58382c70ef2373449982dd13e20ac408f801507ea2ffc2c487471bb205f46b887d70e820642019c17102d600440788238802f005c012402f800620ba013c0b11229009600180238056245200bc013000e078c3de841101e22d1403c80cd019208f41f981050c9615ac0138a99016a08e40148237052208742288094800f004c0018143000e03240928017082203a472080270c96022471782c7006e044200bc0c9024a050c00180fb18860414069814f025a105c26e82070319001e0a1800303c608dc2818023024a1d1c0668025002e001c015c0b1105d005e03c817d002e38f44f38085041208fa012c143046e140c29280248047004c0a182370a06000c015802f082204d4177845106e60dc43eb80cd025a3904011818c805f078c41b80fb01a6035473082d9058e00dc124402b99ea050c11b850303c61eac012883701f61404069896a804b004c0018135000e1d14417400783c60bb44858919105a23fc15183128007078c003802b0006105c14a8a71025a2ffc0928193020a00d42678033004a00bc0ba803f1bfe024a01fc01303c6133c0e581bf0096280c055809f1b5e13e456281a916d500be009802503c600ac001841714e2049414a8193025a04145ff8035000e133c019803f0096280c01781c5008e13e470b8daf0109012e23b8ae8808f2b8461281a3187100fe009802503c600ac001841714e2049414a8193025a04145ff8035000e133c01983ef007e187c1748dff08aa35c40088093008a280c5a7802f03fe071461c402583c600ac001841714e2049414a8193025a04145ff8035000e133c01983f30a36183435b861f0fee024c6b881891bd2196c012817506361b846d185b10a8e244406381d5109900ce0258047008600cc0e88c5b1866068c576404b839a012c587819d15f1012e0d4819f1931011e009804b009e068c62d80e3038e011c61c404f802630cc0e881c7005e011c612404b80262bb40e881c7005e2b84023c16f13d100d65108de0806700bc0e68acf03522e22017cac11696068c5a84003805600cc5ff80030c1e0482001c00300561ef407680350066183c0038001008e153c0178245024a16c4025402f8066000c01580070c1e252c01f812501ce1ef407680eb006a139c5338f0f1cba1054039802f098601ba025c1e31272023c4f38d8f00fd) (ReplayFast.packedGroup 5 0x4f2015c00505b9009615882ac802f005c274400580020b6c0028024804f34240e48b80801f36740c0800f0685001e14180068047008c10c82011501008e51c820514450086547820d144d00666628d2303922e1a009c2b1046606ea006c48f0976069c26c4007825e1cfa000c003001a222c00080071112026c42681270fd21e8c19a882e800f000409387e9001a1e8c08080130bde222c39b801910ae0acc01088870372099461b884d057a008c37886bd139a20f4268839101ba0b141dd8007004e0f8c1f980768047049c3f4857f0d023684125838d03ce16cc7394019800200343d180130bde222c00c860f10820b5200cc7a3024e1fa4220857f01be057444388190c3e2102009c001024e1fa400980b9001a005c40c8dcd0f46097444582c501ba213443b852d057a016a00bc1490049004e012800d0026005c20785630e6e0b1401380f30479005e00680011b9a222c0938887064e20ba009c56908a6118c15883af0046011471c400d8002017c012400190fe00044d881e30efa0a9c00187fb0f76003400f89970a360bb404c8b9700260b1401340138076010c08e8b1c801b00044d880030f7600343fd815903c60a9c00c80050692005c0094019856204c41638e7102f20cec39489ab00b90036307837f0031000601282c5004a000405f8e70800300940f1802b132e21fc04c801f001a2e3c011813700022d540e68b9f1d56054a006c025001a0d144d98e5b0fd20af44ac402b80061eec01582b100460b142de84550a060302015c1e301ae21fc150800d05ae0d1419e400d83c6035c43f82a11d1e0acc19e4001801a0acc000802b0e1e12a43bd802f005a06dc527852f0a1e39f2017c2c5004900ae012802b058a00b601282b31c4100ae0128001001a364c0b582b303c606dc2a786970c3e00ac0a88153004e0f8c1f980bf018e030c05d804907a60cc41ba85ef043a27ac034808f062e279402f891480570acc0db82d90a9d009600187ba800300342048d93056612bc7458f13138e060c54c8049061e04942f7800105ba177c01680a1004a00ac0458ad903161fec058879c805b0acc011400185b20c3c09282b3000219a40508025005700ac0a0813f16822cf40d18abe805704940f180e510c21e840c58261023207145b04025921202c440840238b7a0ad2006cb27001a0b0c17282430dfd003600681430765003615981e303fa3c940c08d9d1b3e183c30d8473001e06642f7800d03f6049c020400d83fa3674006818108e23a446cf817f1d160acc6c981bd03c607bc45181c70392013200ec3b504b6099c3d9815b0fcd006e05280268027004c47189b10033))) (q (ReplayFast.packedGroup 4 0xdfc00e8778801b001c0c2812b04ce00da004c2d70562004400f80030011001e0f1801f000e000c158801105ae002600d87ba800f000400282b1029a00a4156870f05ae0dd40048ab30466004c1d480c7000e39c400b4007800a06146b4821b183900060a68185000209f400c800d0416021c14282b1003e000c003845101f100061428279000a0ac4159800109fa18242c181871c361374258875d003d0066158854a8017002c45181c903dd002e0058486801b008c0108a7c8017002c5bf82031715002e10d820f16f5001e13c827d000d002634580190016002402c82b7001a2dac0e38b80801b07240e88cc08013002c012868b00620c74004800d0392198c0e88c8d0d46330431c82b1030a2acc0c08bf308de125c5e38051042e036c033400d96c22dac0e38b810562060424a8d9c8013002c012803105be123c0b284bb00a61944019818f001a2dac0e384ef03a606c45c08b83030a09dc0048b7a801b002c01281a7063a00b400640258d16009c0e481d11986009466040278d162e145b58025038e009a019c6710d760c74006400b8d16331c5c481c51a120adc02c800b0466349a004c1e903d60022005c1c51a12009468c8185056214fc55981811b3a301c0f7846f00160bac007869904820ce40c78197193100b618e86d30c6e) (q (ReplayFast.packedGroup 1 0xac400a89330011001e00382b30072000c002801280130aac1198ab3001e002a001c1e3029a000415980090d160b5c0038005030a000c00687c91266) (ReplayFast.packedGroup 0 0x5e00ac0038f290006078c0008005030a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22016 : (runProg 6 (evenMask 217) (s22016,get4 s22016 0) p22016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h78 h84 h86 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u96 := (R (R u88 (R (R (R Z1249 u84 84) u86 86) u87 87) 88) u120 120)
  have u72 := (R (R u88 (R (R (R Z1250 u84 84) u86 86) u87 87) 88) u120 120)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s22016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5050 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1309,Z6116,Z1309,Z1309⟩,⟨(R u43 Z2246 43),Z7247,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3246⟩,⟨⟨(R u1 Z200 1),(R (R Z5184 u78 78) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1499 93),Z6528,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z7480,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1782,Z6809,Z1782,Z1782⟩,⟨(R u113 Z2725 113),(R Z7733 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3873⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5699 u112 112),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z2021,(R Z6992 u92 92),Z2021,Z2021⟩,(R u107 Z3028 107),(R Z4698 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1326,Z6306,Z1326,Z1326⟩,⟨(R u109 Z2313 109),Z7289,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R Z273 u8 8),(R Z5206 u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1536,Z6598,Z1536,Z1536⟩,⟨(R u49 Z2532 49),Z7533,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨Z589,(R (R (R Z5414 u56 56) u84 84) u120 120),Z589,Z589⟩,⟨Z1866,Z6855,Z1866,Z1866⟩,⟨Z2787,(R Z7758 u92 92),Z2787,Z2787⟩,(R Z4104 u112 112)⟩,⟨⟨Z993,(R (R Z5834 u56 56) u120 120),Z993,Z993⟩,⟨(R (R Z2075 u8 8) u56 56),Z7021,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,Z3076,(R (R Z4916 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5100 u78 78) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z6352,Z1360,Z1360⟩,⟨(R u45 Z2330 45),Z7418,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩,⟨⟨(R u72 Z383 72),Z5244,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1592,Z6716,Z1592,Z1592⟩,⟨(R u113 Z2603 113),(R Z7588 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩,⟨⟨(R u16 Z685 16),(R Z5491 u86 86),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u109 Z1925 109),(R Z6907 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2947,Z7786,Z2947,Z2947⟩,Z4202⟩,⟨⟨Z1101,Z5960,Z1101,Z1101⟩,⟨Z2195,Z7081,Z2195,Z2195⟩,(R u109 Z3145 109),(R (R Z4937 u84 84) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z5133 u78 78) u112 112),Z139,Z139⟩,⟨Z1421,Z6420,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7452 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩,⟨⟨Z478,Z5301,Z478,Z478⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6780,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2675 u120 120),Z7626,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3823⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R (R Z5583 u56 56) u87 87) u120 120),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1983,(R Z6949 u92 92),Z1983,Z1983⟩,⟨Z2987,Z7833,Z2987,Z2987⟩,Z4448⟩,⟨⟨Z1166,Z6032,Z1166,Z1166⟩,⟨(R u107 Z2229 107),(R Z7192 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3196,(R (R (R Z4975 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5054,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1314,Z6134,Z1314,Z1314⟩,⟨(R u43 Z2251 43),(R Z7255 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3261⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1504 93),(R Z6556 u92 92),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2519 113),Z7485,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩,⟨⟨(R u107 Z547 107),(R Z5387 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1819 107),(R Z6839 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2754,(R Z7737 u92 92),Z2754,Z2754⟩,Z3878⟩,⟨⟨Z936,(R (R Z5798 u56 56) u120 120),Z936,Z936⟩,⟨Z2044,(R Z6997 u92 92),Z2044,Z2044⟩,(R u107 Z3037 107),(R Z4706 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5080 u78 78) u84 84),Z35,Z35⟩,⟨Z1340,Z6314,Z1340,Z1340⟩,⟨(R u109 Z2317 109),Z7402,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3324⟩,⟨⟨Z300,(R Z5210 u86 86),Z300,Z300⟩,⟨(R (R Z1540 u29 29) u32 32),Z6626,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u113 Z2552 113),Z7537,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3691⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5419 u86 86) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1877,Z6869,Z1877,Z1877⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7765 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨Z1003,(R (R Z5849 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u72 Z2088 72),Z7027,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R Z3100 u92 92),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5106 u78 78) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1371,Z6372,Z1371,Z1371⟩,⟨(R u45 Z2335 45),(R Z7434 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5254 u56 56) u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u96 Z1604 96),Z6722,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2614 113),(R Z7595 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3773⟩,⟨⟨Z724,(R (R (R Z5503 u56 56) u86 86) u120 120),Z724,Z724⟩,⟨Z1943,Z6915,Z1943,Z1943⟩,⟨Z2965,Z7790,Z2965,Z2965⟩,Z4224⟩,⟨⟨Z1105,Z5976,Z1105,Z1105⟩,⟨Z2200,Z7098,Z2200,Z2200⟩,Z3158,(R Z4946 u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5137 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1428,Z6430,Z1428,Z1428⟩,⟨(R u49 Z2490 49),Z7457,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨Z489,(R Z5306 u112 112),Z489,Z489⟩,⟨Z1754,Z6787,Z1754,Z1754⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7693 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3843⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5594 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1989,Z6960,Z1989,Z1989⟩,⟨Z2991,Z7848,Z2991,Z2991⟩,(R Z4494 u112 112)⟩,⟨⟨Z1257,Z6052,Z1257,Z1257⟩,⟨(R u107 Z2234 107),Z7200,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3202,(R (R Z4998 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5059 u78 78) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1318,Z6152,Z1318,Z1318⟩,⟨(R u107 Z2272 107),Z7261,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3265⟩,⟨⟨(R u65 Z233 65),(R Z5192 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1510 93),(R Z6568 u92 92),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2524 49),Z7496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3601⟩,⟨⟨(R u107 Z556 107),(R Z5401 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1840,(R Z6846 u92 92),Z1840,Z1840⟩,⟨Z2768,(R Z7743 u92 92),Z2768,Z2768⟩,Z3882⟩,⟨⟨Z982,(R (R Z5811 u56 56) u120 120),Z982,Z982⟩,⟨Z2049,Z7002,Z2049,Z2049⟩,(R u107 Z3045 107),(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5085 u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1350,Z6332,Z1350,Z1350⟩,⟨(R u109 Z2322 109),Z7406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R Z323 u8 8),(R Z5220 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u96 (R u93 Z1546 93) 96),Z6680,(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,⟨(R u113 Z2556 113),Z7552,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨(R u45 Z622 45),(R (R Z5430 u86 86) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1885,Z6873,Z1885,Z1885⟩,⟨(R Z2839 u87 87),Z7776,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4144 u78 78)⟩,⟨⟨Z1045,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1045,Z1045⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7036,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3104 u92 92),Z4924⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5113 u78 78) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1407 u92 92),Z6396,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2360 109),Z7443,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩,⟨⟨(R u1 Z414 1),(R (R Z5281 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1611 93),Z6733,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2628,Z7599,Z2628,Z2628⟩,Z3797⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5517 u56 56) u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1962,(R Z6936 u92 92),Z1962,Z1962⟩,⟨Z2972,Z7795,Z2972,Z2972⟩,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1115,Z5996,Z1115,Z1115⟩,⟨Z2204,Z7138,Z2204,Z2204⟩,Z3176,(R (R Z4952 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5163 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1435 u32 32),Z6438,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u113 Z2507 113),Z7463,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨Z501,Z5310,Z501,Z501⟩,⟨Z1770,Z6792,Z1770,Z1770⟩,⟨(R u49 Z2694 49),Z7700,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1993,Z6965,Z1993,Z1993⟩,Z2995,(R Z4604 u112 112)⟩,⟨⟨Z1278,Z6072,Z1278,Z1278⟩,⟨(R u107 Z2238 107),Z7216,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3208,(R Z5031 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1322,Z6204,Z1322,Z1322⟩,⟨(R u45 Z2297 45),Z7270,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3291⟩,⟨⟨Z267,(R Z5196 u84 84),Z267,Z267⟩,⟨(R u93 Z1516 93),Z6588,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2528 49),(R Z7527 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨(R u16 Z576 16),(R (R Z5410 u84 84) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1849,Z6850,Z1849,Z1849⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7750 u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,Z3886⟩,⟨⟨(R Z986 u84 84),(R Z5829 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2060,Z7006,Z2060,Z2060⟩,Z3067,(R (R Z4907 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5090 u78 78) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1354 u92 92),Z6344,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7413 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R u72 Z333 72),Z5235,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1572,Z6700,Z1572,Z1572⟩,⟨(R u49 Z2576 49),Z7560,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5453 u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1889,Z6883,Z1889,Z1889⟩,⟨(R u113 Z2934 113),Z7781,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1068 u29 29),(R (R Z5869 u56 56) u120 120),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2175,Z7069,Z2175,Z2175⟩,(R u109 Z3137 109),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5124 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1411 u92 92),(R Z6412 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7448 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3458⟩,⟨⟨Z459,(R (R Z5294 u56 56) u120 120),Z459,Z459⟩,⟨(R u96 (R u88 Z1660 88) 96),Z6755,(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,⟨(R Z2651 u56 56),Z7604,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3811⟩,⟨⟨(R u16 Z778 16),(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1979,Z6941,Z1979,Z1979⟩,⟨Z2983,Z7819,Z2983,Z2983⟩,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z1162,Z6012,Z1162,Z1162⟩,⟨(R u43 Z2225 43),Z7142,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3184,(R (R (R Z4962 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5175 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1494 93),Z6448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z7474,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3524⟩,⟨⟨(R Z508 u78 78),(R (R (R (R Z5336 u56 56) u84 84) u87 87) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1778,Z6802,Z1778,Z1778⟩,⟨(R u113 Z2714 113),Z7711,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3863⟩,⟨⟨Z905,(R (R Z5648 u56 56) u120 120),Z905,Z905⟩,⟨Z2006,Z6970,Z2006,Z2006⟩,Z2999,(R Z4676 u112 112)⟩,⟨⟨(R u93 Z1293 93),Z6088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R Z7238 u92 92),Z2242,Z2242⟩,Z3232,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5051 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1310,Z6118,Z1310,Z1310⟩,⟨(R u43 Z2247 43),(R Z7248 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3255⟩,⟨⟨(R u1 Z206 1),(R (R Z5185 u78 78) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1500 93),(R Z6536 u92 92),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2516 113),Z7482,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u43 Z531 43),(R (R Z5358 u84 84) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u43 Z1789 43),Z6812,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2726 113),(R Z7734 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3874⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5700 u112 112),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2032,(R Z6993 u92 92),Z2032,Z2032⟩,(R u107 Z3031 107),(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5075 u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,Z6308,Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z7292,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨(R u72 Z277 72),(R Z5207 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1537,Z6600,Z1537,Z1537⟩,⟨(R u113 Z2549 113),Z7534,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨Z593,(R Z5415 u84 84),Z593,Z593⟩,⟨Z1873,Z6857,Z1873,Z1873⟩,⟨Z2807,(R Z7759 u92 92),Z2807,Z2807⟩,(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z997,(R (R (R Z5843 u56 56) u112 112) u120 120),Z997,Z997⟩,⟨Z2076,Z7022,Z2076,Z2076⟩,Z3077,(R (R (R Z4917 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5101 u78 78) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1361,(R Z6364 u92 92),Z1361,Z1361⟩,⟨(R u45 Z2331 45),Z7419,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5245,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u96 (R u93 Z1599 93) 96),Z6717,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R u113 Z2604 113),(R Z7590 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩,⟨⟨(R u16 Z686 16),(R Z5492 u86 86),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u109 Z1930 109),Z6908,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2958,Z7787,Z2958,Z2958⟩,Z4204⟩,⟨⟨Z1102,Z5964,Z1102,Z1102⟩,⟨Z2196,Z7086,Z2196,Z2196⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4938 u84 84) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5134 u56 56) u78 78) u120 120),Z141,Z141⟩,⟨Z1422,Z6422,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7453,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3493⟩,⟨⟨Z480,(R (R (R Z5303 u56 56) u112 112) u120 120),Z480,Z480⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6783 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2676 u84 84) u120 120),Z7627,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3825⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5584 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1985,Z6950,Z1985,Z1985⟩,⟨Z2988,Z7838,Z2988,Z2988⟩,(R Z4450 u112 112)⟩,⟨⟨Z1167,Z6036,Z1167,Z1167⟩,⟨(R u107 Z2230 107),Z7193,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3197,(R Z4986 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5056,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1315,Z6136,Z1315,Z1315⟩,⟨(R u43 Z2252 43),(R Z7256 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3262⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1506 93),(R Z6560 u92 92),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2521 113),Z7488,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3586⟩,⟨⟨(R u107 Z548 107),(R (R Z5392 u84 84) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1827 107),(R Z6842 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2755 u56 56),(R Z7738 u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3879⟩,⟨⟨Z941,(R (R (R Z5807 u56 56) u112 112) u120 120),Z941,Z941⟩,⟨Z2046,(R Z6999 u92 92),Z2046,Z2046⟩,(R u107 Z3041 107),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5081 u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z6316,Z1341,Z1341⟩,⟨(R u109 Z2319 109),Z7403,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨Z320,(R (R Z5217 u86 86) u112 112),Z320,Z320⟩,⟨(R (R Z1541 u29 29) u32 32),Z6628,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u113 Z2553 113),Z7538,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3696⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5426 u86 86) u87 87) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1879,Z6870,Z1879,Z1879⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7768 u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(R (R Z4136 u78 78) u87 87)⟩,⟨⟨Z1004,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1004,Z1004⟩,⟨(R (R Z2096 u112 112) u120 120),Z7030,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R Z3101 u92 92),(R Z4921 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1383,Z6384,Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z7435,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3412⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5255,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u96 Z1605 96),Z6725,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2616 113),(R Z7596 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3793⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5504 u56 56) u86 86) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1955,Z6932,Z1955,Z1955⟩,⟨Z2968,Z7791,Z2968,Z2968⟩,Z4228⟩,⟨⟨Z1112,Z5978,Z1112,Z1112⟩,⟨Z2201,(R Z7128 u92 92),Z2201,Z2201⟩,Z3169,(R (R Z4947 u84 84) u112 112)⟩⟩,⟨⟨⟨Z165,(R Z5157 u78 78),Z165,Z165⟩,⟨Z1429,Z6432,Z1429,Z1429⟩,⟨(R u49 Z2499 49),Z7458,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3500⟩,⟨⟨Z495,(R (R Z5307 u56 56) u120 120),Z495,Z495⟩,⟨Z1755,Z6788,Z1755,Z1755⟩,⟨Z2681,(R Z7694 u92 92),Z2681,Z2681⟩,Z3845⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5621 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1990,(R Z6961 u92 92),Z1990,Z1990⟩,⟨Z2992,Z7851,Z2992,Z2992⟩,(R Z4496 u112 112)⟩,⟨⟨Z1258,(R Z6064 u92 92),Z1258,Z1258⟩,⟨(R u107 Z2235 107),Z7201,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3205,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5060 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1319,Z6160,Z1319,Z1319⟩,⟨(R u107 Z2276 107),Z7263,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3267⟩,⟨⟨(R u65 Z237 65),(R (R Z5193 u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1513 93),Z6572,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2525 49),(R Z7522 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3602⟩,⟨⟨(R u107 Z557 107),(R Z5405 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1841,(R Z6847 u92 92),Z1841,Z1841⟩,⟨Z2777,(R Z7745 u92 92),Z2777,Z2777⟩,Z3883⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5812 u56 56) u120 120),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2050,Z7003,Z2050,Z2050⟩,Z3052,Z4732⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1351,Z6336,Z1351,Z1351⟩,⟨(R u109 Z2323 109),Z7407,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨(R u72 Z328 72),(R Z5221 u86 86),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u96 (R u93 Z1549 93) 96),Z6688,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u113 Z2557 113),Z7553,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3713⟩,⟨⟨(R u109 Z657 109),(R Z5435 u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1886,Z6874,Z1886,Z1886⟩,⟨(R u49 Z2902 49),Z7777,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4164 u78 78)⟩,⟨⟨(R Z1063 u29 29),(R (R (R Z5865 u56 56) u112 112) u120 120),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7044,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3105,Z4925⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5115 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1408 u92 92),Z6400,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7444 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3439⟩,⟨⟨(R u65 Z437 65),(R Z5287 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1614 93),Z6739,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2648,Z7600,Z2648,Z2648⟩,Z3799⟩,⟨⟨(R Z774 u80 80),(R (R Z5527 u87 87) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1970,Z6937,Z1970,Z1970⟩,⟨Z2973,Z7796,Z2973,Z2973⟩,Z4244⟩,⟨⟨Z1159,Z6000,Z1159,Z1159⟩,⟨Z2205,Z7139,Z2205,Z2205⟩,Z3179,(R Z4953 u86 86)⟩⟩,⟨⟨⟨Z176,(R Z5166 u78 78),Z176,Z176⟩,⟨(R Z1436 u32 32),Z6440,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u113 Z2508 113),Z7464,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨Z505,(R (R (R Z5322 u84 84) u86 86) u112 112),Z505,Z505⟩,⟨Z1774,Z6797,Z1774,Z1774⟩,⟨(R u113 Z2708 113),Z7702,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3859⟩,⟨⟨Z883,(R Z5644 u112 112),Z883,Z883⟩,⟨Z1994,Z6966,Z1994,Z1994⟩,Z2996,Z4624⟩,⟨⟨(R u93 Z1281 93),Z6080,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2239 107),(R Z7217 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3209,(R (R Z5032 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5070 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1323,Z6296,Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z7279,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z268 u8 8),(R (R Z5203 u84 84) u112 112),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1517 93),Z6590,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2529 49),(R Z7530 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3633⟩,⟨⟨(R u16 Z577 16),(R (R Z5411 u84 84) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1850,Z6851,Z1850,Z1850⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7752 u92 92),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(R Z4052 u78 78)⟩,⟨⟨(R Z988 u87 87),(R Z5830 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z2072 u8 8) u56 56),Z7007,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,Z3070,(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5094 u78 78) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1355 u92 92),Z6346,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2327 109),Z7414,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R u72 Z335 72),Z5241,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1589,Z6708,Z1589,Z1589⟩,⟨(R u49 Z2579 49),(R Z7578 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 Z1892 45),Z6892,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2937 113),Z7782,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4180 u78 78)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5870 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2177,(R Z7072 u92 92),Z2177,Z2177⟩,(R u109 Z3139 109),Z4934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5125 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1415,Z6414,Z1415,Z1415⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7449 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3472⟩,⟨⟨Z471,Z5296,Z471,Z471⟩,⟨(R u96 (R u88 Z1666 88) 96),Z6758,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,⟨(R Z2653 u56 56),Z7608,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3813⟩,⟨⟨(R u16 Z781 16),(R (R Z5579 u87 87) u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1980,Z6942,Z1980,Z1980⟩,⟨Z2984,Z7822,Z2984,Z2984⟩,(R (R (R Z4298 u56 56) u84 84) u120 120)⟩,⟨⟨Z1163,Z6016,Z1163,Z1163⟩,⟨(R u107 Z2226 107),Z7144,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3189,(R Z4964 u86 86)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5176 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1495 93),(R Z6494 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z7475,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3553⟩,⟨⟨(R Z510 u78 78),(R (R Z5338 u84 84) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1779,Z6803,Z1779,Z1779⟩,⟨(R u113 Z2718 113),Z7728,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3864⟩,⟨⟨Z906,(R (R Z5649 u56 56) u120 120),Z906,Z906⟩,⟨Z2017,(R Z6982 u92 92),Z2017,Z2017⟩,(R u43 Z3005 43),Z4688⟩,⟨⟨Z1304,Z6092,Z1304,Z1304⟩,⟨(R u43 Z2243 43),Z7239,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3234,(R (R (R Z5047 u56 56) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5052 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1311,Z6120,Z1311,Z1311⟩,⟨(R u43 Z2248 43),(R Z7249 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3258⟩,⟨⟨(R u65 Z221 65),(R (R Z5186 u78 78) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1501 93),(R Z6540 u92 92),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2517 113),Z7483,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3579⟩,⟨⟨(R u107 Z542 107),(R Z5362 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1815 107),Z6813,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2731,(R Z7735 u92 92),Z2731,Z2731⟩,Z3875⟩,⟨⟨(R Z933 u84 84),(R Z5791 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2038,(R Z6994 u92 92),Z2038,Z2038⟩,(R u107 Z3033 107),(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5076 u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1332,(R Z6310 u92 92),Z1332,Z1332⟩,⟨(R u109 Z2315 109),Z7398,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨(R u72 Z286 72),(R (R Z5208 u86 86) u87 87),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1538,Z6616,Z1538,Z1538⟩,⟨(R u113 Z2550 113),Z7535,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5416 u84 84),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1875,Z6858,Z1875,Z1875⟩,⟨(R Z2810 u56 56),(R Z7762 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4112⟩,⟨⟨Z998,(R (R Z5847 u56 56) u120 120),Z998,Z998⟩,⟨(R u72 Z2079 72),Z7023,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z3089,(R Z4918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5102 u78 78) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1362,Z6366,Z1362,Z1362⟩,⟨(R u45 Z2332 45),Z7420,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3386⟩,⟨⟨(R u72 Z386 72),Z5250,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z6718,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R u113 Z2605 113),(R Z7592 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩,⟨⟨Z688,(R (R (R (R Z5499 u56 56) u86 86) u112 112) u120 120),Z688,Z688⟩,⟨(R u109 Z1931 109),Z6912,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2959,Z7788,Z2959,Z2959⟩,Z4206⟩,⟨⟨Z1103,Z5970,Z1103,Z1103⟩,⟨Z2197,Z7094,Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109),(R Z4939 u84 84)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5135 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1423,Z6426,Z1423,Z1423⟩,⟨(R u16 Z2455 16),Z7455,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3495⟩,⟨⟨Z483,(R Z5304 u112 112),Z483,Z483⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6784,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7629,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5586 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1986,Z6953,Z1986,Z1986⟩,⟨Z2989,Z7839,Z2989,Z2989⟩,(R Z4452 u112 112)⟩,⟨⟨Z1168,Z6044,Z1168,Z1168⟩,⟨(R u107 Z2232 107),Z7194,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3198,(R (R Z4987 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5057 u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1316,Z6140,Z1316,Z1316⟩,⟨(R u107 Z2270 107),Z7257,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3263⟩,⟨⟨(R u65 Z231 65),(R Z5190 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1507 93),(R Z6562 u92 92),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2522,(R Z7491 u92 92),Z2522,Z2522⟩,Z3598⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5393 u56 56) u84 84) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1828 107),(R Z6843 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2757 u56 56),(R Z7739 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3880⟩,⟨⟨Z959,(R Z5808 u112 112),Z959,Z959⟩,⟨Z2047,(R Z7000 u92 92),Z2047,Z2047⟩,(R u107 Z3042 107),(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5083 u78 78) u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1342,Z6320,Z1342,Z1342⟩,⟨(R u109 Z2320 109),Z7404,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩,⟨⟨(R Z321 u8 8),(R (R (R Z5218 u56 56) u86 86) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1542 u29 29) u32 32),Z6670,(R (R Z1542 u29 29) u32 32),(R (R Z1542 u29 29) u32 32)⟩,⟨(R u113 Z2554 113),Z7543,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1882,Z6871,Z1882,Z1882⟩,⟨(R (R Z2837 u87 87) u120 120),Z7772,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(R Z4138 u78 78)⟩,⟨⟨Z1005,(R Z5855 u112 112),Z1005,Z1005⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7031,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3102 u92 92),(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1385,Z6388,Z1385,Z1385⟩,⟨(R u45 Z2338 45),Z7441,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3417⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5256,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u96 Z1608 96),Z6726,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2617 113),Z7597,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3794⟩,⟨⟨Z761,(R Z5507 u86 86),Z761,Z761⟩,⟨Z1956,Z6933,Z1956,Z1956⟩,⟨Z2970,Z7792,Z2970,Z2970⟩,(R Z4236 u112 112)⟩,⟨⟨Z1113,Z5980,Z1113,Z1113⟩,⟨Z2202,(R Z7136 u92 92),Z2202,Z2202⟩,Z3171,(R (R (R Z4948 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1433,Z6434,Z1433,Z1433⟩,⟨(R u49 Z2505 49),Z7459,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨Z499,(R (R Z5308 u56 56) u120 120),Z499,Z499⟩,⟨Z1756,Z6789,Z1756,Z1756⟩,⟨(R u49 Z2682 49),(R Z7695 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5634 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1991,Z6962,Z1991,Z1991⟩,⟨Z2993,Z7852,Z2993,Z2993⟩,Z4592⟩,⟨⟨(R Z1275 u29 29),Z6066,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2236 107),Z7206,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3206,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5066 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1320,Z6168,Z1320,Z1320⟩,⟨(R u107 Z2277 107),Z7264,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3270⟩,⟨⟨(R u65 Z239 65),(R (R Z5194 u84 84) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1514 93),Z6580,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2526 49),(R Z7523 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5408 u56 56) u84 84) u112 112) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1843,Z6848,Z1843,Z1843⟩,⟨(R Z2781 u120 120),(R Z7746 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3884⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5819 u56 56) u120 120),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2051,Z7004,Z2051,Z2051⟩,Z3063,(R (R Z4905 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5087 u78 78) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1352,Z6340,Z1352,Z1352⟩,⟨(R u109 Z2324 109),Z7410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨(R u72 Z330 72),(R (R Z5230 u87 87) u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u93 Z1552 93),Z6692,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2558 113),Z7557,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3715⟩,⟨⟨(R u109 Z659 109),(R (R Z5449 u86 86) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1887,Z6875,Z1887,Z1887⟩,⟨(R u113 Z2921 113),Z7778,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z1065,(R Z5866 u112 112),Z1065,Z1065⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7051,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3108 45),Z4929⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5122 u78 78) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1409 u92 92),Z6406,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2363 109),(R Z7445 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3454⟩,⟨⟨(R u65 Z440 65),(R (R Z5288 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1617,Z6742,Z1617,Z1617⟩,⟨(R Z2649 u56 56),Z7601,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3800⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5562 u56 56) u87 87) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1972,Z6938,Z1972,Z1972⟩,⟨Z2978,Z7811,Z2978,Z2978⟩,Z4246⟩,⟨⟨Z1160,Z6006,Z1160,Z1160⟩,⟨Z2206,Z7140,Z2206,Z2206⟩,Z3181,(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1439 u32 32),Z6442,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u113 Z2509 113),Z7466,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩,⟨⟨(R Z506 u78 78),(R (R Z5328 u84 84) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1775,Z6800,Z1775,Z1775⟩,⟨(R u113 Z2712 113),Z7703,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3860⟩,⟨⟨Z894,(R Z5645 u112 112),Z894,Z894⟩,⟨Z1995,Z6967,Z1995,Z1995⟩,Z2997,(R Z4632 u112 112)⟩,⟨⟨(R u93 Z1286 93),Z6082,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2240 107),Z7218,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3210,(R (R Z5038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5071 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,Z6298,Z1324,Z1324⟩,⟨(R u45 Z2300 45),Z7286,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u96 Z3297 96)⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5204 u56 56) u84 84) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1518 93),Z6592,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2530 49),Z7531,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635⟩,⟨⟨Z579,(R (R (R Z5412 u56 56) u84 84) u120 120),Z579,Z579⟩,⟨Z1853,Z6852,Z1853,Z1853⟩,⟨(R Z2785 u86 86),(R Z7753 u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩,(R Z4068 u87 87)⟩,⟨⟨Z991,(R (R Z5832 u56 56) u120 120),Z991,Z991⟩,⟨(R (R Z2073 u8 8) u56 56),Z7008,(R (R Z2073 u8 8) u56 56),(R (R Z2073 u8 8) u56 56)⟩,Z3073,(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5097 u78 78) u86 86) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1356 u92 92),Z6348,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),Z7415,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨(R Z352 u87 87),(R Z5242 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1590,Z6712,Z1590,Z1590⟩,⟨(R u49 Z2588 49),Z7579,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3758⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u109 Z1918 109),Z6903,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2942,Z7783,Z2942,Z2942⟩,(R Z4184 u78 78)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z5871 u56 56) u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2178,Z7073,Z2178,Z2178⟩,(R u109 (R u93 Z3141 93) 109),Z4935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5126 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1416,Z6416,Z1416,Z1416⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7450 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3488⟩,⟨⟨Z472,(R (R Z5299 u56 56) u120 120),Z472,Z472⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z6760,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R Z2654 u56 56),Z7611,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3816⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5581 u56 56) u87 87) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1981,Z6943,Z1981,Z1981⟩,⟨Z2985,Z7829,Z2985,Z2985⟩,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z1164,Z6020,Z1164,Z1164⟩,⟨(R u107 Z2227 107),Z7189,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3193,(R Z4965 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5179 u56 56) u78 78) u120 120),Z194,Z194⟩,⟨(R u93 Z1497 93),(R Z6496 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z7478,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩,⟨⟨(R Z511 u78 78),(R (R Z5339 u84 84) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1780,Z6805,Z1780,Z1780⟩,⟨(R u113 Z2719 113),Z7729,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩,⟨⟨Z907,(R Z5682 u112 112),Z907,Z907⟩,⟨Z2018,Z6983,Z2018,Z2018⟩,(R u43 Z3009 43),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨⟨Z1307,Z6100,Z1307,Z1307⟩,⟨(R u43 Z2244 43),Z7244,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3235,(R Z5048 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5053 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1312,(R Z6132 u92 92),Z1312,Z1312⟩,⟨(R u43 Z2250 43),(R Z7253 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3260⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1503 93),(R Z6552 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2518 113),Z7484,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3582⟩,⟨⟨(R u107 Z545 107),(R (R Z5385 u84 84) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1818 107),Z6833,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2734,(R Z7736 u92 92),Z2734,Z2734⟩,Z3876⟩,⟨⟨(R Z934 u86 86),(R (R Z5792 u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2043,(R Z6996 u92 92),Z2043,Z2043⟩,(R u107 Z3035 107),(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5079 u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1338,(R Z6312 u92 92),Z1338,Z1338⟩,⟨(R u109 Z2316 109),(R Z7401 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5209 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1539,Z6620,Z1539,Z1539⟩,⟨(R u113 Z2551 113),Z7536,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩,⟨⟨(R Z613 u80 80),(R Z5417 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1876,Z6863,Z1876,Z1876⟩,⟨(R Z2834 u120 120),(R Z7764 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z999,(R (R Z5848 u56 56) u120 120),Z999,Z999⟩,⟨(R u72 Z2082 72),Z7026,(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z3099,(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5103 u78 78) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1365,Z6368,Z1365,Z1365⟩,⟨(R u45 Z2333 45),Z7422,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3388⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5253 u112 112),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R Z6721 u92 92),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨(R u113 Z2613 113),(R Z7593 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩,⟨⟨Z696,(R (R Z5501 u86 86) u112 112),Z696,Z696⟩,⟨Z1939,Z6914,Z1939,Z1939⟩,⟨Z2962,Z7789,Z2962,Z2962⟩,Z4208⟩,⟨⟨Z1104,Z5972,Z1104,Z1104⟩,⟨Z2199,(R Z7097 u92 92),Z2199,Z2199⟩,(R u109 (R u93 Z3151 93) 109),(R Z4945 u84 84)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5136 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1427,Z6428,Z1427,Z1427⟩,⟨Z2456,Z7456,Z2456,Z2456⟩,Z3496⟩,⟨⟨Z488,(R Z5305 u112 112),Z488,Z488⟩,⟨Z1731,Z6785,Z1731,Z1731⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7688 u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5593 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1988,Z6954,Z1988,Z1988⟩,⟨Z2990,Z7845,Z2990,Z2990⟩,Z4464⟩,⟨⟨Z1254,Z6050,Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z7199,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3201,(R Z4997 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5058 u78 78) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1317,Z6148,Z1317,Z1317⟩,⟨(R u107 Z2271 107),Z7260,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3264⟩,⟨⟨(R u65 Z232 65),(R Z5191 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1509 93),(R Z6564 u92 92),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u49 Z2523 49),Z7492,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3599⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1837,(R Z6844 u92 92),Z1837,Z1837⟩,⟨Z2759,(R Z7740 u92 92),Z2759,Z2759⟩,Z3881⟩,⟨⟨Z960,(R Z5809 u112 112),Z960,Z960⟩,⟨Z2048,Z7001,Z2048,Z2048⟩,(R u107 Z3044 107),(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1343,Z6330,Z1343,Z1343⟩,⟨(R u109 Z2321 109),Z7405,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨(R Z322 u8 8),(R Z5219 u86 86),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1545 u32 32),Z6672,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2555 113),Z7545,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5429 u86 86) u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1884,Z6872,Z1884,Z1884⟩,⟨(R (R Z2838 u87 87) u120 120),Z7775,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R Z4142 u78 78)⟩,⟨⟨Z1009,(R (R (R Z5863 u56 56) u112 112) u120 120),Z1009,Z1009⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7033,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3103 u92 92),(R Z4923 u87 87)⟩⟩,⟨⟨⟨Z88,(R (R Z5112 u78 78) u87 87),Z88,Z88⟩,⟨Z1397,Z6392,Z1397,Z1397⟩,⟨(R u45 Z2339 45),Z7442,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3418⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5280 u112 112),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1610 93),Z6727,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2626,Z7598,Z2626,Z2626⟩,Z3795⟩,⟨⟨(R Z772 u80 80),(R Z5508 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1959,Z6935,Z1959,Z1959⟩,⟨Z2971,Z7793,Z2971,Z2971⟩,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z1114,(R Z5992 u92 92),Z1114,Z1114⟩,⟨Z2203,Z7137,Z2203,Z2203⟩,Z3173,(R Z4949 u84 84)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5162 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1434 u32 32),Z6436,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u113 Z2506 113),Z7460,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨Z500,(R (R Z5309 u56 56) u120 120),Z500,Z500⟩,⟨Z1768,Z6790,Z1768,Z1768⟩,⟨(R u49 Z2688 49),(R Z7696 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5638 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1992,Z6963,Z1992,Z1992⟩,Z2994,Z4596⟩,⟨⟨(R Z1276 u29 29),Z6068,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2237 107),Z7213,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3207,(R Z5024 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5068 u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1321,Z6182,Z1321,Z1321⟩,⟨(R u107 Z2278 107),Z7269,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3276⟩,⟨⟨Z244,(R Z5195 u84 84),Z244,Z244⟩,⟨(R u93 Z1515 93),Z6584,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2527 49),(R Z7526 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩,⟨⟨Z565,(R (R Z5409 u84 84) u112 112),Z565,Z565⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z7747 u92 92),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,Z3885⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5828 u56 56) u112 112) u120 120),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2054,Z7005,Z2054,Z2054⟩,Z3065,(R (R Z4906 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5088 u78 78) u86 86) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,Z6342,Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z7412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5231 u56 56) u87 87) u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u96 Z1558 96),Z6696,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2575,Z7558,Z2575,Z2575⟩,Z3716⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1888,Z6877,Z1888,Z1888⟩,⟨(R u113 Z2928 113),Z7779,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z1067 u29 29),(R Z5868 u112 112),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2155,Z7068,Z2155,Z2155⟩,(R u109 Z3134 109),(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1410 u92 92),(R Z6410 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7447 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3456⟩,⟨⟨Z455,(R Z5293 u112 112),Z455,Z455⟩,⟨(R u96 (R u88 Z1653 88) 96),Z6751,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R Z2650 u56 56),Z7602,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3810⟩,⟨⟨Z776,(R (R (R Z5568 u56 56) u87 87) u120 120),Z776,Z776⟩,⟨Z1975,Z6940,Z1975,Z1975⟩,⟨Z2979,Z7814,Z2979,Z2979⟩,Z4248⟩,⟨⟨Z1161,Z6008,Z1161,Z1161⟩,⟨(R u43 Z2211 43),Z7141,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3182,(R (R Z4961 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1493 93),Z6446,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z7467,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5335 u84 84) u87 87) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1777,Z6801,Z1777,Z1777⟩,⟨(R u113 Z2713 113),Z7704,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩,⟨⟨Z904,(R (R Z5647 u56 56) u120 120),Z904,Z904⟩,⟨Z1996,Z6968,Z1996,Z1996⟩,Z2998,(R Z4656 u112 112)⟩,⟨⟨(R u93 Z1292 93),Z6084,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2241 107),Z7225,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211,(R (R Z5043 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5073 u78 78) u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1325,Z6300,Z1325,Z1325⟩,⟨(R u45 Z2309 45),Z7288,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u96 Z3303 96)⟩,⟨⟨Z272,(R Z5205 u84 84),Z272,Z272⟩,⟨Z1519,Z6596,Z1519,Z1519⟩,⟨(R u49 Z2531 49),Z7532,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1856,Z6853,Z1856,Z1856⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z7755 u92 92),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,Z4096⟩,⟨⟨Z992,(R (R Z5833 u56 56) u120 120),Z992,Z992⟩,⟨(R (R Z2074 u8 8) u56 56),Z7012,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,Z3075,(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1359 u92 92),Z6350,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2329,Z7417,Z2329,Z2329⟩,Z3375⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5243 u56 56) u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1591,Z6714,Z1591,Z1591⟩,⟨(R u113 Z2602 113),Z7586,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3759⟩,⟨⟨(R u16 Z683 16),(R (R Z5489 u86 86) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u109 Z1924 109),Z6906,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2946,Z7784,Z2946,Z2946⟩,(R Z4200 u87 87)⟩,⟨⟨Z1100,Z5956,Z1100,Z1100⟩,⟨Z2179,Z7077,Z2179,Z2179⟩,(R u109 Z3143 109),Z4936⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5132 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1417,Z6418,Z1417,Z1417⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7451 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩,⟨⟨Z475,Z5300,Z475,Z475⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6779,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2662,Z7623,Z2662,Z2662⟩,Z3818⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5582 u56 56) u87 87) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1982,Z6945,Z1982,Z1982⟩,⟨Z2986,Z7832,Z2986,Z2986⟩,(R (R (R Z4408 u56 56) u87 87) u120 120)⟩,⟨⟨Z1165,Z6028,Z1165,Z1165⟩,⟨(R u107 Z2228 107),Z7191,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3195,(R (R Z4974 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1498 93),Z6526,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),Z7479,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨Z512,(R (R Z5347 u84 84) u112 112),Z512,Z512⟩,⟨Z1781,(R Z6808 u92 92),Z1781,Z1781⟩,⟨(R u113 Z2720 113),Z7732,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (R Z5698 u56 56) u112 112) u120 120),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z2020,Z6990,Z2020,Z2020⟩,(R u43 Z3018 43),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨Z1308,Z6112,Z1308,Z1308⟩,⟨(R u43 Z2245 43),Z7246,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3239,(R Z5049 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22016 ok22016)
