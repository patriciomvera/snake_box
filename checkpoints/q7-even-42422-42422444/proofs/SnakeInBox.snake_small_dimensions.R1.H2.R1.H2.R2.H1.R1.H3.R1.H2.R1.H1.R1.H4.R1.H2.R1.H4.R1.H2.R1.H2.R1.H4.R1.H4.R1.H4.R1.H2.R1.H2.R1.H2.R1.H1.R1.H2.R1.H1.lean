import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s28351 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 7822104113566684741648) (lf 1155209) (lf 1155209)) (node (lf 8707709976289488486540) (lf 9372062992111659581512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139655) (lf 1157560360539963508) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982617780) (lf 137454792163436) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 9346855575561) (lf 9297996769550045495326) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 1157502079175065608) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101254) (lf 91268994875406) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 69827243729007)) (node (node (lf 120409073901723) (lf 9371783753541599313964) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 1157559254585868308) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 15838576662) (lf 14967070927) (lf 14967070927)) (lf 3490079)) (node (node (lf 12215238823) (lf 9371873829932193398836) (lf 12215238823) (lf 12215238823)) (node (lf 118211393167559) (lf 1157554858015686698) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 111062083518506) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 1188972293469110281) (lf 8043492068447412797464) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 105015105872015) (lf 8855401038958056620110) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 91268592222216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2039929)) (node (node (lf 417815) (lf 8855211866882985787432) (lf 417815) (lf 417815)) (node (lf 135801968418983) (lf 1157560353292206088) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885013) (lf 1125977980356378638) (lf 16711885013) (lf 16711885013)) (lf 1056889)) (node (node (lf 103914386186381) (lf 9372026947921477763116) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309039) (lf 141303753916438) (lf 4228309039) (lf 4228309039)) (node (lf 1827025) (lf 111061009776666) (lf 1827025) (lf 1827025)) (lf 3522857)) (node (node (lf 101716168335497) (lf 8855392018564662329398) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 1125997774183022642) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574827) (lf 9002893911361545863218) (lf 69826572574827) (lf 69826572574827)) (lf 3228009))) (node (node (node (lf 42334217707533) (lf 9372062965723380514840) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 9298276022413756923988) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 135249057988616) (lf 16174948559) (lf 16174948559)) (lf 68727732002907)) (node (node (lf 954862087519273109) (lf 9371783751342576058408) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639145) (lf 1157552656979132428) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967399051418) (lf 107762072190996) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3383707)) (node (node (lf 122606218076303) (lf 9297978763947629002798) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 1157518573728776228) (lf 1564861) (lf 1564861)) (node (lf 66528037642281) (lf 801730901007810596) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 102816082665643) (lf 8855364999165921312826) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486246157188972619) (lf 1157559257941311558) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856946225) (lf 111063828348996) (lf 62129856946225) (lf 62129856946225)) (lf 3178869))) (node (node (node (lf 918828892453732493) (lf 8855419025868775440412) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102266796671155) (lf 9372063002007264231514) (lf 102266796671155) (lf 102266796671155)) (node (lf 1098999269854716052) (lf 129751768203276) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 68727732084845)) (node (node (lf 972878685320454280) (lf 9150566937645734903848) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 103916399648923) (lf 1157554856136638478) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 801731996492808214) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 160531650773029) (lf 9371900848231422787630) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 1157532867514368038) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 107763280150566) (lf 7449976939) (lf 7449976939)) (lf 3424585)) (node (node (lf 97318390292621) (lf 9372080998813587701818) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 2105454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 137455464251570) (lf 129755928952906) (lf 137455464251570) (lf 137455464251570)) (lf 3244411)))) (node (node (node (node (lf 1220749) (lf 8855211853688846254096) (lf 1220749) (lf 1220749)) (node (lf 61026184060971) (lf 9150539935839179931724) (lf 61026184060971) (lf 61026184060971)) (node (lf 43435743043599) (lf 78074452492296) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440148023) (lf 135256305746036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849055752) (lf 9298077834343338311710) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002839869819446395028) (lf 1157518571849728008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401625) (lf 107761669537806) (lf 5973401625) (lf 5973401625)) (lf 69826975227999)) (node (node (lf 119859250954395) (lf 8855355984270085161004) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107381) (lf 141298384551958) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 16778215446) (lf 14967038111) (lf 14967038111)) (lf 3227941)) (node (node (lf 22542605918217) (lf 8855419039062914973748) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1125993376136511530) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314407980) (lf 129753781469226) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3473761))) (node (node (node (lf 11342585993) (lf 8855211858086892765208) (lf 11342585993) (lf 11342585993)) (node (lf 855780697969082510) (lf 8855419053356566134862) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 999912930287337614) (lf 801715507845021704) (lf 999912930287337614) (lf 999912930287337614)) (lf 113643749955258445950812216)) (node (node (lf 3557007381) (lf 8855220874082240544808) (lf 3557007381) (lf 3557007381)) (node (lf 1107989974287311026) (lf 141296639590412) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1794139) (lf 81371242610708) (lf 1794139) (lf 1794139)) (lf 2105593)) (node (node (lf 8117414157133615890572) (lf 7600869301964008489006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 1157522971104264218) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 10335666202) (lf 1810641) (lf 1810641)) (lf 3309867)) (node (node (lf 128104447385737) (lf 9371909859828724056118) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 17248583748) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574767) (lf 108863597101106) (lf 69826572574767) (lf 69826572574767)) (lf 3309933))) (node (node (node (lf 1207006484530069517) (lf 8043492070646436053020) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686313) (lf 9298140915524447191126) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 639588120282644492) (lf 16174948553) (lf 16174948553)) (lf 69827243630651)) (node (node (lf 30238650343447) (lf 8043681228427855724584) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 1125988426924900364) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 129752305074196) (lf 6241869909) (lf 6241869909)) (lf 3293449)) (node (node (lf 1318945) (lf 8855337970971087274030) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 1157536165915082788) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098088) (lf 891802893555384356) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178821)) (node (node (lf 12483657899) (lf 8043744288718243676218) (lf 12483657899) (lf 12483657899)) (node (lf 14631403723) (lf 13557047370) (lf 14631403723) (lf 14631403723)) (node (lf 132507057856689) (lf 134153572876356) (lf 132507057856689) (lf 132507057856689)) (lf 3211639))) (node (node (node (lf 43433863553039) (lf 9298239962830412316700) (lf 43433863553039) (lf 43433863553039)) (node (lf 29140480991253) (lf 9372081028500401651824) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 137448349712396) (lf 1761367) (lf 1761367)) (lf 68727329366077)) (node (node (lf 32437673631771) (lf 9372026945722454507560) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 1157562552718147598) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832803997) (lf 91266847391766) (lf 14832803997) (lf 14832803997)) (lf 3358995)) (node (node (lf 11611218085) (lf 9150666020136072118318) (lf 11611218085) (lf 11611218085)) (node (lf 178126521466949) (lf 1157552658723962918) (lf 178126521466949) (lf 178126521466949)) (node (lf 8255299691) (lf 11140972582) (lf 8255299691) (lf 8255299691)) (lf 3162443)) (node (node (lf 130303739125925) (lf 9298077857433082495048) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 1157554862176436328) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528305913909) (lf 137452510462026) (lf 66528305913909) (lf 66528305913909)) (lf 3375485)))) (node (node (node (node (lf 1613973) (lf 9371765723749927010320) (lf 1613973) (lf 1613973)) (node (lf 61026049810447) (lf 8855419052257054507084) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 801715503818260488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1684412239320891446)) (node (node (lf 7674566190327676371080) (lf 8043744273325080887326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 30239992635415) (lf 9127075848) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 127552879132686) (lf 8120901705) (lf 8120901705)) (lf 1153061709118619870)) (node (node (lf 51129237069845) (lf 8855364991469339918380) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058221) (lf 1318934) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 91269800181786) (lf 778333) (lf 778333)) (lf 3211559)) (node (node (lf 57727112224777) (lf 8043618185729653817398) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1157536166854606898) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091565) (lf 137450362978346) (lf 139104396091565) (lf 139104396091565)) (lf 3162467))) (node (node (node (lf 13490266249) (lf 9371765728147973521432) (lf 13490266249) (lf 13490266249)) (node (lf 3288719401) (lf 9150666037728258162766) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 108860778528776) (lf 5436448841) (lf 5436448841)) (lf 136905641238745)) (node (node (lf 46732801155093) (lf 9150395800859894513704) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 1157516373094875148) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 6567788569145960087572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3252619)) (node (node (lf 34636696870927) (lf 9371756733043346669614) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 17248239642) (lf 17114325179) (lf 17114325179)) (node (lf 2105561) (lf 1062934181837635610) (lf 2105561) (lf 2105561)) (lf 3391797)) (node (node (lf 8560118009301034123400) (lf 9372026953419035902006) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906121) (lf 1157559257807093828) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438094895) (lf 127555295051826) (lf 69826438094895) (lf 69826438094895)) (lf 3309935))) (node (node (node (lf 13758505101) (lf 9371765730346996776988) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 9372026971011221946454) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 90169349013516) (lf 64327135043605) (lf 64327135043605)) (lf 13946297033705294348346)) (node (node (lf 5838725143) (lf 9298077839840896450600) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 1157518572252381198) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 137448886583316) (lf 6241820749) (lf 6241820749)) (lf 3293453)) (node (node (lf 270353) (lf 9298077843139431333934) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 141298250924068) (lf 2105533) (lf 2105533)) (node (lf 136905372803241) (lf 11006754852) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)) (node (node (lf 33538124898341) (lf 8855419042361449857082) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162635) (lf 141300801060938) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153054011328954544) (lf 127556637229126) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3408249))) (node (node (node (lf 113810124972175) (lf 8043537107742221467678) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 141298653020193) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 6567707501054132387854) (lf 65427317907479) (lf 65427317907479)) (lf 139105067245805)) (node (node (lf 50031738724379) (lf 7600842279266732589100) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001260109979) (lf 1157522970701611028) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376087631) (lf 882803388063301654) (lf 6376087631) (lf 6376087631)) (lf 3490073)) (node (node (lf 1368103) (lf 9371765743541136310324) (lf 1368103) (lf 1368103)) (node (lf 14295867589) (lf 1157560355305472038) (lf 14295867589) (lf 14295867589)) (node (lf 8255266859) (lf 7231925411090868355114) (lf 8255266859) (lf 8255266859)) (lf 3342667)) (node (node (lf 130304007577765) (lf 9371873840927309676616) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 1157562558757945448) (lf 121509793849485) (lf 121509793849485)) (node (lf 1675407238955171892) (lf 129757942218856) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473789)))) (node (node (node (node (lf 22541666230281) (lf 9372026932528314974224) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318524477583) (lf 9298276018015710412876) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 7453223270889304653832) (lf 122609439695047) (lf 122609439695047)) (lf 140204444672183)) (node (node (lf 188437) (lf 9371927861033094037534) (lf 188437) (lf 188437)) (node (lf 65424633159703) (lf 88519813742600) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 135249460641806) (lf 14564384969) (lf 14564384969)) (lf 1153061708849987774)) (node (node (lf 85837127663781805736230924) (lf 9371909854331165917228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 141302814277654) (lf 16980091053) (lf 16980091053)) (node (lf 729169) (lf 801725403449671706) (lf 729169) (lf 729169)) (lf 3326247)) (node (node (lf 101716168335525) (lf 9371864823832450269238) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 1157554858552557618) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 138554573168812) (lf 7453367409167124955186) (lf 138554573168812) (lf 138554573168812)) (lf 3309923))) (node (node (node (lf 900812294652559497) (lf 9298113859841822457880) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703085) (lf 9372081009808703979598) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 127552476479496) (lf 5436416017) (lf 5436416017)) (lf 2056315)) (node (node (lf 12147990677) (lf 9150404808059149271080) (lf 12147990677) (lf 12147990677)) (node (lf 3825541145) (lf 9395511308) (lf 3825541145) (lf 3825541145)) (node (lf 122610245001371) (lf 7231925398996240449556) (lf 122610245001371) (lf 122610245001371)) (lf 3449251)) (node (node (lf 52231030431767) (lf 7822239238048180518958) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325167) (lf 1157559254988521498) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 6567806592340562624548) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3350935)) (node (node (lf 10994736881380318609451) (lf 8043699252721969889338) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8560262142083443753096) (lf 17248600134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503584176538449985582) (lf 135251876560946) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457393))) (node (node (node (lf 11611119757) (lf 8043699236229295472668) (lf 11611119757) (lf 11611119757)) (node (lf 102816619602099) (lf 9150666044325327929434) (lf 102816619602099) (lf 102816619602099)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (lf 139105067032763)) (node (node (lf 84628054252200188107194376) (lf 8855401018067335692328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949019) (lf 1157533965415399438) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241755165) (lf 747687700647411734) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 1319057) (lf 9298086850338686091310) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1157562554194542628) (lf 1450145) (lf 1450145)) (node (lf 136355549880488) (lf 7453286337776762372134) (lf 136355549880488) (lf 136355549880488)) (lf 3260743)) (node (node (lf 59926403915789) (lf 9298239979323086733370) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 17248878696) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007219) (lf 135253218738246) (lf 2007219) (lf 2007219)) (lf 3506553))) (node (node (node (lf 113260302041231) (lf 8043591150937750011934) (lf 113260302041231) (lf 113260302041231)) (node (lf 101716973740181) (lf 17247879201) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101254) (lf 9529638926) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445872513900345000124)) (node (node (lf 6107389979) (lf 9297969755648862617644) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 17248190484) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 13153894422) (lf 8523604055) (lf 8523604055)) (lf 3473693)) (node (node (lf 161631833538599) (lf 7822338320538517733428) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 1157533967294447658) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68726792478797) (lf 107763548586026) (lf 68726792478797) (lf 68726792478797)) (lf 3391829)) (node (node (lf 130304812884109) (lf 8855419050058031251528) (lf 130304812884109) (lf 130304812884109)) (node (lf 8117504253868195217548) (lf 1157562559026380908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443416757) (lf 137454523727976) (lf 16443416757) (lf 16443416757)) (lf 3383707))))) (node (node (node (node (node (lf 1220745) (lf 8043492064049366286352) (lf 1220745) (lf 1220745)) (node (lf 8707709974640019669132) (lf 9372081006510169096264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 1126035157578367094) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 16375513198) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 9371783745845017919518) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 1157503178686709768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135254830145734) (lf 93468018163726) (lf 135254830145734) (lf 135254830145734)) (lf 69827243728991)) (node (node (lf 102265185861787) (lf 7527172396562072010796) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094009373) (lf 1157560354097512468) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 901142) (lf 14967070879) (lf 14967070879)) (lf 3522847)) (node (node (lf 1384489) (lf 8855392017465150701620) (lf 1384489) (lf 1384489)) (node (lf 13826064583) (lf 141298653577258) (lf 13826064583) (lf 13826064583)) (node (lf 62129722466349) (lf 909820590599782442) (lf 62129722466349) (lf 62129722466349)) (lf 3375457))) (node (node (node (lf 1188989885655154697) (lf 9150296712871999160344) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7010555477762724118670) (lf 9150548944137946316878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936862535504150670) (lf 93467615510536) (lf 936862535504150670) (lf 936862535504150670)) (lf 66528440393833)) (node (node (lf 417819) (lf 7379481348182792060968) (lf 417819) (lf 417819)) (node (lf 135802505322663) (lf 1125988426656464904) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 747678904554274836) (lf 16711885001) (lf 16711885001)) (lf 1056881)) (node (node (lf 121508719730837) (lf 9298276000423524368428) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309023) (lf 141304022384662) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 9224281848650087874586) (lf 2105567) (lf 2105567)) (lf 3162411)) (node (node (lf 128105521160359) (lf 9371900852629469298742) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 1157562555134066738) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929871) (lf 9076680887656518287410) (lf 62129856929871) (lf 62129856929871)) (lf 3309929))) (node (node (node (lf 42334217805837) (lf 9372080980121890029592) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702697) (lf 9372081013107238862932) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 137448081276936) (lf 14027448465) (lf 14027448465)) (lf 68727732002875)) (node (node (lf 2080579607) (lf 7527172394363048755240) (lf 2080579607) (lf 2080579607)) (node (lf 12416639129) (lf 1157554856002420748) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 108861583835156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178761)) (node (node (lf 999903581619609754) (lf 9297996778346138517550) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1564857) (lf 1157522971775352868) (lf 1564857) (lf 1564857)) (node (lf 62129453998121) (lf 107763145932836) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 102266259734699) (lf 9298086856935755857978) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416455883) (lf 1157560357452955718) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991998988336) (lf 127556503011396) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277173))) (node (node (node (lf 1171471) (lf 9150566931048665137180) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9372081016405773746266) (lf 1482805) (lf 1482805)) (node (lf 1098997070629994644) (lf 9396142092) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 68727732019293)) (node (node (lf 7969822190145161560200) (lf 9298140890235679752232) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399583387) (lf 141296774529038) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 909818389160312854) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 160532187643941) (lf 9150548926545760272430) (lf 160532187643941) (lf 160532187643941)) (node (lf 46734412161093) (lf 1157533967026012198) (lf 46734412161093) (lf 46734412161093)) (node (lf 8255283307) (lf 108862791794726) (lf 8255283307) (lf 8255283307)) (lf 3457353)) (node (node (lf 130304007577771) (lf 7600977402648716738632) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 17248977012) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007157) (lf 13556891722) (lf 2007157) (lf 2007157)) (lf 3277179)))) (node (node (node (node (lf 1351821) (lf 7822203192758487072784) (lf 1351821) (lf 1351821)) (node (lf 25841409253391) (lf 9298113888429124780108) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 639585921259388936) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975031351) (lf 137455329034356) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 7896134291938117009438) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 1157532865501102088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 882783599672721422) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186634747998)) (node (node (lf 119859250970779) (lf 9150503889449974857772) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107373) (lf 141298653020182) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 137447141654550) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 57727112241189) (lf 9298239976024551850036) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 1157562554597195818) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429734148749316948012) (lf 11409408042) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3490145))) (node (node (node (lf 13490069641) (lf 9371720692151699734552) (lf 13490069641) (lf 13490069641)) (node (lf 855780697969049742) (lf 9150566958536455831630) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465229) (lf 9076599799773481287688) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445145505848)) (node (node (lf 5704687637) (lf 9150368779262130241576) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974287311014) (lf 1157509776025010188) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626206978123) (lf 6125012668180596998164) (lf 67626206978123) (lf 67626206978123)) (lf 2105585)) (node (node (lf 1302559) (lf 7822230230848925761582) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 1157532866709061658) (lf 12819325111) (lf 12819325111)) (node (lf 2105565) (lf 134150754304026) (lf 2105565) (lf 2105565)) (lf 3326251)) (node (node (lf 128105521160329) (lf 8855419040162426601526) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 1157552660737228868) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129856700463) (lf 891810590136778802) (lf 62129856700463) (lf 62129856700463)) (lf 3211631))) (node (node (node (lf 1207006484530167821) (lf 9371657643955939688476) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686289) (lf 9371927891819419615318) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (lf 69827243499579)) (node (node (lf 47830836387863) (lf 8855337967672552390696) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 1157562552583929868) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 9933013012) (lf 6241869901) (lf 6241869901)) (lf 3326217)) (node (node (lf 270367) (lf 9150485876150976970798) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 17248321572) (lf 1548473) (lf 1548473)) (node (lf 1621357445551554600) (lf 111061680865316) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227973)) (node (node (lf 12483674283) (lf 9150548933142830039098) (lf 12483674283) (lf 12483674283)) (node (lf 14631420107) (lf 17248632906) (lf 14631420107) (lf 14631420107)) (node (lf 1153054011597586640) (lf 135253084520516) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3252619))) (node (node (node (lf 1215997190170869775) (lf 9372026939125384740892) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 64324987412517) (lf 9372081032898448162936) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 9076842996352382992396) (lf 65426915254343) (lf 65426915254343)) (lf 114852675792889672658288700)) (node (node (lf 50029859676187) (lf 9298275998224501112872) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610987) (lf 1157515274120101908) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353229) (lf 11408850966) (lf 16980353229) (lf 16980353229)) (lf 3408153)) (node (node (lf 12148088997) (lf 9298276001523035996206) (lf 12148088997) (lf 12148088997)) (node (lf 117111747322053) (lf 1157554857747251238) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960523) (lf 134151559610406) (lf 7449960523) (lf 7449960523)) (lf 3195211)) (node (node (lf 103915460059277) (lf 9371864833728054919240) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871749) (lf 141302814326888) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 1062960570116702282) (lf 68727329169461) (lf 68727329169461)) (lf 3391869)))) (node (node (node (node (lf 1613989) (lf 8043618164838932889616) (lf 1613989) (lf 1613989)) (node (lf 61026049777679) (lf 9298140910026889052236) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 9126985736) (lf 114912858300615) (lf 114912858300615)) (lf 1684415537855774774)) (node (node (lf 7674638256168252850316) (lf 8855419026968287068190) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 17248092168) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 129751902421006) (lf 5973286937) (lf 5973286937)) (lf 1153061709118619838)) (node (node (lf 51129237069837) (lf 9298086849239174463532) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 1056790) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 93468823470106) (lf 778329) (lf 778329)) (lf 3227943)) (node (node (lf 89464347826477860678582280) (lf 8855337975369133785142) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259986953) (lf 11946696754) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057627309) (lf 1062942977930657834) (lf 132507057627309) (lf 132507057627309)) (lf 3195235))) (node (node (node (lf 110511187435657) (lf 8043618169236979400728) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 9298239990318203011150) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 111059801817096) (lf 7583965261) (lf 7583965261)) (lf 9445854497302812229816)) (node (node (lf 99516339658901) (lf 7379517376979811090472) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639465) (lf 1157518572118163468) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 91269397528596) (lf 138003542139083) (lf 138003542139083)) (lf 3318163)) (node (node (lf 52228882915343) (lf 6863008546213539004462) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292335) (lf 1157552657918656538) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 1125984577426145306) (lf 1777825) (lf 1777825)) (lf 3424565)) (node (node (lf 8560118009301034107016) (lf 9372062982216054931510) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 1157560357318737988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584177088541573198) (lf 129754318340146) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 8043618171436002656284) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 9298276023513268551766) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230484) (lf 91268860657676) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 13946306040904549089338)) (node (node (lf 13745439023113) (lf 9371864816135868874792) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624193450027) (lf 1157522970298957838) (lf 67624193450027) (lf 67624193450027)) (node (lf 8389369941) (lf 1062930883302752276) (lf 8389369941) (lf 8389369941)) (lf 3326221)) (node (node (lf 1319071) (lf 7896134300734210031662) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 1157559255659610148) (lf 1515697) (lf 1515697)) (node (lf 132506789159081) (lf 135250937036836) (lf 132506789159081) (lf 132506789159081)) (lf 3162439)) (node (node (lf 24741897609229) (lf 9150566947541339553850) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688581) (lf 1157559258209747018) (lf 51132458688581) (lf 51132458688581)) (node (lf 9445818463007429755056) (lf 129755660517446) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3424633))) (node (node (node (lf 113811198713999) (lf 8855193846986918133790) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 141300398063649) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 81373390077966) (lf 65426780905495) (lf 65426780905495)) (lf 139104664527037)) (node (node (lf 3959676955) (lf 8855220876281263800364) (lf 3959676955) (lf 3959676955)) (node (lf 138001260044443) (lf 9932382228) (lf 138001260044443) (lf 138001260044443)) (node (lf 8523604059) (lf 909824986230177814) (lf 8523604059) (lf 8523604059)) (lf 3375389)) (node (node (lf 30239724216359) (lf 8043618184630142189620) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561924391109) (lf 1157562554328760358) (lf 116561924391109) (lf 116561924391109)) (node (lf 7181262891) (lf 97867943788586) (lf 7181262891) (lf 7181262891)) (lf 3391821)) (node (node (lf 130304007577741) (lf 8855401035659521736776) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 141303082762348) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712114389) (lf 15570157672) (lf 16712114389) (lf 16712114389)) (lf 3506557)))) (node (node (node (node (lf 40133852274697) (lf 9372080975723843518480) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105904807) (lf 9372062994310682837068) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 90169080578056) (lf 113813078204559) (lf 113813078204559)) (lf 136905775308983)) (node (node (lf 221205) (lf 9298239963929923944478) (lf 221205) (lf 221205)) (node (lf 101717107957927) (lf 141296371875848) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 137448483930126) (lf 16711885015) (lf 16711885015)) (lf 2105473)) (node (node (lf 86322065875085) (lf 8855419034664868462636) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 141303082745878) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 9224173762259030786074) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424553)) (node (node (lf 92919941079177) (lf 7896134305132256542774) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 141299190448178) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957301805228) (lf 107764085456946) (lf 131957301805228) (lf 131957301805228)) (lf 3342691))) (node (node (node (lf 1155085) (lf 9371909843336049639448) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 9371909876321398472788) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 129751499767816) (lf 7583965201) (lf 7583965201)) (lf 69827377979499)) (node (node (lf 14295474325) (lf 9371765736944066543656) (lf 14295474325) (lf 14295474325)) (node (lf 8120639529) (lf 10805673996) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 7453286327881157722132) (lf 138003407790235) (lf 138003407790235)) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 7896026214343152943150) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 1157560354500165658) (lf 17114325151) (lf 17114325151)) (node (lf 2900074) (lf 7453250307880231714852) (lf 2900074) (lf 2900074)) (lf 3375425)) (node (node (lf 1342130966160048171) (lf 9298077849736501100602) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1663051) (lf 1157552660871446598) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 137450899849266) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 13758603405) (lf 9371864809538799108124) (lf 13758603405) (lf 13758603405)) (node (lf 12282405043) (lf 9298239996915272777818) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 108861046964236) (lf 134704470204565) (lf 134704470204565)) (lf 16846119099)) (node (node (lf 828750302635262088) (lf 9150548923247225389096) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67623924883483) (lf 1157536164438687758) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369885) (lf 891802890870751254) (lf 8389369885) (lf 8389369885)) (lf 3293455)) (node (node (lf 1351717) (lf 9371873826633658515502) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 765703206922960934) (lf 2105521) (lf 2105521)) (node (lf 131957033337000) (lf 97867675353126) (lf 131957033337000) (lf 131957033337000)) (lf 3293511)) (node (node (lf 90673421238059478307651596) (lf 9372026955618059157562) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 15838576673) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056439) (lf 137452242026566) (lf 2056439) (lf 2056439)) (lf 3539321))) (node (node (node (lf 113261375783055) (lf 8043600158137004769310) (lf 113261375783055) (lf 113261375783055)) (node (lf 103915996995749) (lf 141303619682337) (lf 103915996995749) (lf 103915996995749)) (node (lf 122060287959238) (lf 6567734522651896659982) (lf 122060287959238) (lf 122060287959238)) (lf 9445872513899808129212)) (node (node (lf 102815008792731) (lf 8855256905078282829868) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 1157552657516003348) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 13288128534) (lf 8523604047) (lf 8523604047)) (lf 3490077)) (node (node (lf 100617059377319) (lf 9298077846437966217268) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 1157536166317735978) (lf 179225630408775) (lf 179225630408775)) (node (lf 68726792478765) (lf 108863060230186) (lf 68726792478765) (lf 68726792478765)) (lf 3424597)) (node (node (lf 6936768500368374268044) (lf 9150566955237920948296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 141303619682414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028053) (lf 15838593132) (lf 139104933028053) (lf 139104933028053)) (lf 3473791))))) (node (node (node (node (node (lf 1351817) (lf 6641584550441164013584) (lf 1351817) (lf 1351817)) (node (lf 8707709976289488437388) (lf 8855365009061525962828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534087) (lf 1157562559697469558) (lf 52232104534087) (lf 52232104534087)) (node (lf 69827109511255) (lf 16509747310) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072140) (lf 8043681222930297585694) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002857885867424759972) (lf 1157506477221642248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 97866064740366) (lf 5973401685) (lf 5973401685)) (lf 69827243663455)) (node (node (lf 119857371906203) (lf 7600977387255553949740) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107757) (lf 1157562553120800788) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 16375513110) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 26940786663461) (lf 9298113875234985246772) (lf 26940786663461) (lf 26940786663461)) (node (lf 14362935495) (lf 1157559256062263338) (lf 14362935495) (lf 14362935495)) (node (lf 68726792233005) (lf 9224281857446180896810) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 1188989886728896521) (lf 8855193843688383250456) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 855780697969082534) (lf 9298122896727891165262) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 999913480378728590) (lf 7453286321284087955464) (lf 999913480378728590) (lf 999913480378728590)) (lf 66528306077785)) (node (node (lf 1234013787435221012) (lf 7527055300772736909352) (lf 1234013787435221012) (lf 1234013787435221012)) (node (lf 855785096552530086) (lf 1157562552315494408) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711884953) (lf 909808493555531796) (lf 16711884953) (lf 16711884953)) (lf 2105599)) (node (node (lf 8117414157133615939732) (lf 9372062976718496792620) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8523341879) (lf 1157515274522755098) (lf 8523341879) (lf 8523341879)) (node (lf 1826977) (lf 127553684439066) (lf 1826977) (lf 1826977)) (lf 3195179)) (node (node (lf 128104447402121) (lf 8855401025763917086774) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 1157533969039278148) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856929839) (lf 9224254840246463135794) (lf 62129856929839) (lf 62129856929839)) (lf 3178861))) (node (node (node (lf 1206988891270283277) (lf 6346391615862070296604) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702673) (lf 8855419057754612645974) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1062924286232985608) (lf 14027432137) (lf 14027432137)) (lf 68727731871803)) (node (node (lf 3691192343) (lf 7600959370658021179432) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 141296640311308) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820175514) (lf 111060607123476) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211529)) (node (node (lf 8191210140627843104910) (lf 9371783754641110941742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564849) (lf 1157532867380150308) (lf 1564849) (lf 1564849)) (node (lf 66527500509225) (lf 7453376408669798318116) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 102266259734699) (lf 9371873833230728282170) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860593524939) (lf 1157562556476244038) (lf 119860593524939) (lf 119860593524939)) (node (lf 111225898279995991730552880) (lf 129755526299716) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309941))) (node (node (node (lf 25840603766799) (lf 9298140883638609985564) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834789) (lf 9298276037806919712880) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653250196) (lf 134149814779916) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727732019261)) (node (node (lf 1269787) (lf 9371927866530652176424) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 1157559254183215118) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832804045) (lf 11140382742) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 160532187676709) (lf 9371909855430677545006) (lf 160532187676709) (lf 160532187676709)) (node (lf 178125984563269) (lf 1157536166049300518) (lf 178125984563269) (lf 178125984563269)) (node (lf 7315742795) (lf 111061815083046) (lf 7315742795) (lf 7315742795)) (lf 3490121)) (node (node (lf 103915460059301) (lf 8855355999663247949896) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 17248993398) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867093) (lf 134153975529546) (lf 68727597867093) (lf 68727597867093)) (lf 3309947)))) (node (node (node (node (lf 1613965) (lf 6862999522521609830416) (lf 1613965) (lf 1613965)) (node (lf 61026049810471) (lf 9371900864724097204300) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 6124985639985762959368) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537923154006) (lf 137455463252086) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 114908697059465) (lf 8043708244528061857822) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 1157533965012746248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901717) (lf 108861181181966) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634616894)) (node (node (lf 1286173) (lf 9298077842039919706156) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 141300532297750) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 90170288537626) (lf 14966972575) (lf 14966972575)) (lf 3326245)) (node (node (lf 57727112241161) (lf 9372026952319524274228) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 1157532868319674418) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788191944845393964) (lf 134151828045866) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3514795))) (node (node (node (lf 11342651529) (lf 7379481339386699038744) (lf 11342651529) (lf 11342651529)) (node (lf 855780147877691534) (lf 9298140911126400680014) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965263) (lf 9224173752363426136072) (lf 7583965263) (lf 7583965263)) (lf 113643749955257345633878072)) (node (node (lf 29139004497941) (lf 9297942731852075089960) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 738678858970333196) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195851) (lf 84672327663636) (lf 67626341195851) (lf 67626341195851)) (lf 3187075)) (node (node (lf 34636696870935) (lf 9150395804158429397038) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 1157536165243994138) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 135250265948186) (lf 1810593) (lf 1810593)) (lf 3391789)) (node (node (lf 6789194545579406164104) (lf 9371927874227233570870) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 1157554859760517188) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324303) (lf 111062620389426) (lf 69826438324303) (lf 69826438324303)) (lf 3244399))) (node (node (node (lf 10537279629) (lf 8043537106642709839900) (lf 10537279629) (lf 10537279629)) (node (lf 16174686381) (lf 9150666042126304673878) (lf 16174686381) (lf 16174686381)) (node (lf 51132995510293) (lf 9395421196) (lf 51132995510293) (lf 51132995510293)) (lf 67627146502203)) (node (node (lf 47832447000599) (lf 9371846801737359360040) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 1157506477624295438) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 134150351650836) (lf 8389369947) (lf 8389369947)) (lf 3178765)) (node (node (lf 270365) (lf 9371846805035894243374) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 1157552658589745188) (lf 1548465) (lf 1548465)) (node (lf 1621361843598065704) (lf 127554355527716) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260741)) (node (node (lf 1417261) (lf 9298122885732774887482) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1157552661139882058) (lf 1679437) (lf 1679437)) (node (lf 1153054011597586608) (lf 137452107808836) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3277175))) (node (node (node (lf 1216014783430656015) (lf 9372062967922403770396) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339638464533) (lf 141296371245064) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 666610811652964366) (lf 65426915254295) (lf 65426915254295)) (lf 114852675792889672121417788)) (node (node (lf 3959660571) (lf 9372062974519473537064) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 747686058761961492) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832738461) (lf 93465870680086) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 12148121765) (lf 9372062977818008420398) (lf 12148121765) (lf 12148121765)) (node (lf 13758963909) (lf 141298385141798) (lf 13758963909) (lf 13758963909)) (node (lf 7449960491) (lf 135251071254566) (lf 7449960491) (lf 7449960491)) (lf 3244363)) (node (node (lf 130304812884139) (lf 8855365006862502707272) (lf 130304812884139) (lf 130304812884139)) (node (lf 112713566560397) (lf 1157559260223012968) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407239156768852) (lf 9224434997425697816650) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3416479)))) (node (node (node (node (lf 882795696851353736) (lf 8043681215233716191248) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 97318524510375) (lf 9298239989218691383372) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 74774172844040) (lf 114912858300559) (lf 114912858300559)) (lf 16712130775)) (node (node (lf 7674638256168252850312) (lf 9150566932148176764958) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258007) (lf 1157552656710696968) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901657) (lf 9530359822) (lf 8120901657) (lf 8120901657)) (lf 9445881521099733975230)) (node (node (lf 85837127663781805736280084) (lf 9371873825534146887724) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 2105366) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 9224137733462011756570) (lf 761945) (lf 761945)) (lf 3260711)) (node (node (lf 89464347826477860678565896) (lf 9150485880549023481910) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 17248436274) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127393965) (lf 9224434979833511772202) (lf 139104127393965) (lf 139104127393965)) (lf 3228003))) (node (node (node (lf 110512261177481) (lf 9371864807339775852568) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 9372026966613175435342) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 8707773004689676255240) (lf 5436448785) (lf 5436448785)) (lf 9445854497302006923448)) (node (node (lf 117108525703317) (lf 7896026211044618059816) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 1157522970164740108) (lf 3825639449) (lf 3825639449)) (node (lf 121510733373595) (lf 93468420816916) (lf 121510733373595) (lf 121510733373595)) (lf 3350935)) (node (node (lf 52231030431771) (lf 7379517380278345973806) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292319) (lf 1157554856941944858) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 91270471270436) (lf 2105553) (lf 2105553)) (lf 3473717)) (node (node (lf 1400875) (lf 9372080996614564446262) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1157562556342026308) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503584177088541573166) (lf 11946278962) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3408241))) (node (node (node (lf 112710479126669) (lf 9297996768450533867548) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 9372062999808240975958) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 93467883945996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16980599003)) (node (node (lf 84628054252200188107210772) (lf 8855364989270316662824) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 882794047180668942) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 747682203089190934) (lf 6241820701) (lf 6241820701)) (lf 3162383)) (node (node (lf 1319069) (lf 8855364992568851546158) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 1157560355171254308) (lf 1515681) (lf 1515681)) (node (lf 136904835670185) (lf 137449960325156) (lf 136904835670185) (lf 136904835670185)) (lf 3211591)) (node (node (lf 59926403964965) (lf 9298140900131284402234) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 1157560357721391178) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023669) (lf 13288456262) (lf 2023669) (lf 2023669)) (lf 3449251))) (node (node (node (lf 113811198828687) (lf 6862963501421172195358) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593222676) (lf 141300800765985) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 9002677718788222386190) (lf 135804250415303) (lf 135804250415303)) (lf 139104127525053)) (node (node (lf 6107160603) (lf 9371729710346070769708) (lf 6107160603) (lf 6107160603)) (node (lf 9224227824150620029098) (lf 10805739540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087583) (lf 11945787414) (lf 6376087583) (lf 6376087583)) (lf 3391773)) (node (node (lf 161631296618535) (lf 7527172400960118521908) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 1157522972178006058) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 801734199542693930) (lf 1941613) (lf 1941613)) (lf 3490125)) (node (node (lf 130304812884133) (lf 9150548940839411433544) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1157559260491448428) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712114357) (lf 134155988795496) (lf 16712114357) (lf 16712114357)) (lf 3539325)))) (node (node (node (node (lf 40134926016521) (lf 8043483061248158040088) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 9372081008709192351820) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 738665113061720072) (lf 122609439694991) (lf 122609439694991)) (lf 16577650871)) (node (node (lf 417813) (lf 9372026940224896368670) (lf 417813) (lf 417813)) (node (lf 135802102669479) (lf 1157559253780561928) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 1044913186258354190) (lf 14564384921) (lf 14564384921)) (lf 1056895)) (node (node (lf 103914386186389) (lf 9298140892434703007788) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341791) (lf 17247879190) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 107762474844186) (lf 1827037) (lf 1827037)) (lf 3457321)) (node (node (lf 128104447402149) (lf 8855364996966898057270) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 1157559256599134258) (lf 114912455614661) (lf 114912455614661)) (node (lf 138554371571884) (lf 8707746006181656166450) (lf 138554371571884) (lf 138554371571884)) (lf 3178857))) (node (node (node (lf 24740957921293) (lf 8855419023669752184856) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 9298239993616737894484) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9127706632) (lf 14027448525) (lf 14027448525)) (lf 69827377979483)) (node (node (lf 117110136348821) (lf 8043618178033072422952) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 9396297740) (lf 8120639513) (lf 8120639513)) (node (lf 1126021967399051466) (lf 97866467393556) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 8855256906177794457646) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 1157562553523453978) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 93469494558756) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 1342130966965354539) (lf 7896134307331279798330) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246156383649867) (lf 1157554859894734918) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129856946281) (lf 1125997771565678642) (lf 62129856946281) (lf 62129856946281)) (lf 3506545))) (node (node (node (lf 13758734477) (lf 9298113862040845713436) (lf 13758734477) (lf 13758734477)) (node (lf 12550840499) (lf 9372026973210245202010) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854716100) (lf 111060070252556) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1144052860663316666)) (node (node (lf 972865490711117960) (lf 9371909852132142661672) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94905178124558541550600218) (lf 17248141326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 11006148630) (lf 14832853205) (lf 14832853205)) (lf 3326223)) (node (node (lf 29140078370853) (lf 9150539919346505515054) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 1157518573862993958) (lf 2105505) (lf 2105505)) (node (lf 136355079848104) (lf 8707664934791293583398) (lf 136355079848104) (lf 136355079848104)) (lf 3342663)) (node (node (lf 90673421238059478307602444) (lf 9298276008120105762874) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 17248911468) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023603) (lf 1126008766681956422) (lf 2023603) (lf 2023603)) (lf 3187075))) (node (node (node (lf 113261375897743) (lf 9371765731446508404766) (lf 113261375897743) (lf 113261375897743)) (node (lf 134702322573461) (lf 141304022384673) (lf 134702322573461) (lf 134702322573461)) (node (lf 135254830153943) (lf 84671925010446) (lf 135254830153943) (lf 135254830153943)) (lf 9445872510601273245884)) (node (node (lf 120407194837147) (lf 9371765739143089799212) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074925) (lf 1157554856539291668) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 13556596758) (lf 8523603999) (lf 8523603999)) (lf 3522845)) (node (node (lf 11678318759) (lf 9371864822732938641460) (lf 11678318759) (lf 11678318759)) (node (lf 179226167279687) (lf 17248370730) (lf 179226167279687) (lf 179226167279687)) (node (lf 59930564993069) (lf 891806192090267690) (lf 59930564993069) (lf 59930564993069)) (lf 3539285)) (node (node (lf 8707709976289488486564) (lf 9298239987019668127816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 141303753916526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028021) (lf 134156257230956) (lf 139104933028021) (lf 139104933028021)) (lf 3506559))))) (node (node (node (node (node (lf 1613961) (lf 8855193839290336739344) (lf 1613961) (lf 1613961)) (node (lf 1433647) (lf 9298086866831360507980) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 76974940848136) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511223) (lf 16778215534) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849072136) (lf 8043699237328807100446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424759956) (lf 1157516372826439688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901719) (lf 9002812826777043746830) (lf 8120901719) (lf 8120901719)) (lf 69827243663423)) (node (node (lf 981886983952629915) (lf 8043699245025388494892) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107741) (lf 141298250317846) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 16509747222) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 31338833174565) (lf 9371900851529957670964) (lf 31338833174565) (lf 31338833174565)) (node (lf 14362984647) (lf 1157560355573907498) (lf 14362984647) (lf 14362984647)) (node (lf 13429788193594314408012) (lf 127554758180906) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440993))) (node (node (node (lf 1188989886728962057) (lf 6641602569237720039448) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 792729753094504590) (lf 9371909873022863589454) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 999913480378695822) (lf 97865662087176) (lf 999913480378695822) (lf 999913480378695822)) (lf 66528306077753)) (node (node (lf 1220629) (lf 8043564134837543878696) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1157506477490077708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9150562459341049888920) (lf 9932292116) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2105597)) (node (node (lf 8117414157133615939724) (lf 9372080991117006307372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 1157518573057687578) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 129752707727386) (lf 1810649) (lf 1810649)) (lf 3244331)) (node (node (lf 128105521160357) (lf 9150548930943806783542) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 1157536168062566468) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574799) (lf 7453376416366379712562) (lf 69826572574799) (lf 69826572574799)) (lf 3244397))) (node (node (node (lf 1207006483456327693) (lf 6862900449926877265948) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16174686383) (lf 9150566962934502342742) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 78074720927756) (lf 16174948557) (lf 16174948557)) (lf 69827243630683)) (node (node (lf 5838675991) (lf 7896107275837910876200) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 1157559254048997388) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967331803290) (lf 127553281785876) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3227913)) (node (node (lf 999903581619609742) (lf 7600959373956556062766) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564833) (lf 1157533966891794468) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098120) (lf 108862657576996) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3547567)) (node (node (lf 11678351531) (lf 8043735281518988918842) (lf 11678351531) (lf 11678351531)) (node (lf 13826097355) (lf 13556596769) (lf 13826097355) (lf 13826097355)) (node (lf 111225898279994892218925104) (lf 13154238532) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 9371927859933582409756) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299827) (lf 9372063014101892137072) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834291348) (lf 135249326424076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727329366109)) (node (node (lf 2080612379) (lf 9298239969427482083368) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276715) (lf 1157560353694859278) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353237) (lf 1062940778772611094) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 99517413531813) (lf 9371927869829187059758) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521434181) (lf 17248337958) (lf 178126521434181) (lf 178126521434181)) (node (lf 7315742763) (lf 129753513033766) (lf 7315742763) (lf 7315742763)) (lf 3539273)) (node (node (lf 95119232770189) (lf 9150503904843137646664) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 17249026170) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867061) (lf 135253487173706) (lf 68727597867061) (lf 68727597867061)) (lf 3342715)))) (node (node (node (node (lf 1351829) (lf 7600869285471334072336) (lf 1351829) (lf 1351829)) (node (lf 61027123585067) (lf 9298122895628379537484) (lf 61027123585067) (lf 61027123585067)) (node (lf 61029271330831) (lf 81372987424776) (lf 61029271330831) (lf 61029271330831)) (node (lf 1684415537923153974) (lf 1126029657402884204) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 6493974569610265067656) (lf 8043735266125826129950) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 1157536164036034568) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 111060204470286) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186097745982)) (node (node (lf 15944730714125) (lf 9371864818334892130348) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 270358) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 6567788572444494970906) (lf 17114587295) (lf 17114587295)) (lf 3162407)) (node (node (lf 26940786647049) (lf 9372080995515052818484) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1157533967831318578) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091597) (lf 135251339690026) (lf 139104396091597) (lf 139104396091597)) (lf 3539297))) (node (node (node (lf 13490135177) (lf 7822230218754297856024) (lf 13490135177) (lf 13490135177)) (node (lf 3288719405) (lf 9371927887421373104206) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 107761266884616) (lf 5436465169) (lf 5436465169)) (lf 136905775456473)) (node (node (lf 46731190542357) (lf 9371729708147047514152) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 1157515273583230988) (lf 3825655833) (lf 3825655833)) (node (lf 67626072629275) (lf 90169885884436) (lf 67626072629275) (lf 67626072629275)) (lf 3219847)) (node (node (lf 52228882915351) (lf 9297969756748374245422) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 10805788698) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 137449289236506) (lf 1777873) (lf 1777873)) (lf 3506477)) (node (node (lf 8560118009301034123428) (lf 9150666024534118629430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035209) (lf 141300398407748) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324271) (lf 909824988646293554) (lf 69826438324271) (lf 69826438324271)) (lf 3285391))) (node (node (node (lf 11611021453) (lf 8855211860285916020764) (lf 11611021453) (lf 11611021453)) (node (lf 11879653521) (lf 9298239994716249522262) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045589) (lf 84671790792716) (lf 64327672045589) (lf 64327672045589)) (lf 13946306041455445884986)) (node (node (lf 3691241495) (lf 8855355982071061905448) (lf 3691241495) (lf 3691241495)) (node (lf 16711622809) (lf 1157516373229092878) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 135249863294996) (lf 6241869853) (lf 6241869853)) (lf 3244301)) (node (node (lf 270361) (lf 8043699246124900122670) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 1157554857613033508) (lf 1548449) (lf 1548449)) (node (lf 136905372803273) (lf 129753378816036) (lf 136905372803273) (lf 136905372803273)) (lf 3293509)) (node (node (lf 26941055131685) (lf 9371909862027747311674) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1157554860163170378) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011597390000) (lf 111063962566726) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3342711))) (node (node (node (lf 1216014783430770703) (lf 9372080982320913285148) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64325524299813) (lf 88520082333708) (lf 64325524299813) (lf 64325524299813)) (node (lf 65427317907527) (lf 5682263785514463297550) (lf 65427317907527) (lf 65427317907527)) (lf 114852675792886373586534460)) (node (node (lf 6107144219) (lf 9372080988917983051816) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 1157516373631746068) (lf 138001260109995) (lf 138001260109995)) (node (lf 6376087639) (lf 1125993373518610454) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 98967590600869) (lf 9372080992216517935150) (lf 98967590600869) (lf 98967590600869)) (node (lf 14295834821) (lf 1157559255793827878) (lf 14295834821) (lf 14295834821)) (node (lf 8255266891) (lf 137450094542886) (lf 8255266891) (lf 8255266891)) (lf 3293515)) (node (node (lf 130303739125901) (lf 9150512912042392404040) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629963) (lf 1157560359734657128) (lf 130306960629963) (lf 130306960629963)) (node (lf 1675405039931916340) (lf 1126010965705211978) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441021)))) (node (node (node (node (lf 1122313) (lf 9371864802941729341456) (lf 1122313) (lf 1122313)) (node (lf 97318524510351) (lf 9372026965513663807564) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 84671522357256) (lf 114912858267791) (lf 114912858267791)) (lf 140204444672215)) (node (node (lf 7674638256168252833928) (lf 9298140884738121613342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161703) (lf 1157554855733985288) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384981) (lf 134149948997646) (lf 14564384981) (lf 14564384981)) (lf 1153061709118423230)) (node (node (lf 85837127663781805736280076) (lf 9298113870836938735660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 127554154201110) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 97866870046746) (lf 761937) (lf 761937)) (lf 3309863)) (node (node (lf 97318121824421) (lf 9371846809433940754486) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 1157552659529269298) (lf 57729796874249) (lf 57729796874249)) (node (lf 138554573168844) (lf 1125993373519167530) (lf 138554573168844) (lf 138554573168844)) (lf 3260771))) (node (node (node (lf 110512261243017) (lf 9371873814539030609944) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 9372062995410194464846) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 909801898902110216) (lf 7583965257) (lf 7583965257)) (lf 9445854496202495295672)) (node (node (lf 117110136316053) (lf 8855256902879259574312) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 1157533965281181708) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356811) (lf 765693307895758868) (lf 138003676356811) (lf 138003676356811)) (lf 3416479)) (node (node (lf 52228882882575) (lf 7600878309163263246382) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 141297579835418) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 747687705479266340) (lf 1712289) (lf 1712289)) (lf 3506491)) (node (node (lf 32438747504683) (lf 8043681238323460374586) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769480) (lf 1157536168196784198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13503521126143666798638) (lf 134152364916786) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3441009))) (node (node (node (lf 112711552868493) (lf 9371783744745506291740) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 9372081014206750490710) (lf 3959857203) (lf 3959857203)) (node (lf 134704738771141) (lf 97865930522636) (lf 134704738771141) (lf 134704738771141)) (lf 16980598971)) (node (node (lf 84628054252200188107210760) (lf 9150512894450206359592) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 1157532865903755278) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369933) (lf 10334978070) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 1319065) (lf 9150512897748741242926) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1125990077601628196) (lf 2105529) (lf 2105529)) (node (lf 136355549880520) (lf 93469628776486) (lf 136355549880520) (lf 136355549880520)) (lf 3227975)) (node (node (lf 59926403964941) (lf 9371927876426256826426) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 1157562556744679498) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 134153707094086) (lf 2056437) (lf 2056437)) (lf 3473785))) (node (node (node (lf 95668115996815) (lf 8043555122140730982430) (lf 95668115996815) (lf 95668115996815)) (node (lf 101716973740197) (lf 141302814277665) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 693632409685639182) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513900345131196)) (node (node (lf 50031738740763) (lf 7822230229749414133804) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 9933168660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376054863) (lf 1044932977064558614) (lf 6376054863) (lf 6376054863)) (lf 3440925)) (node (node (lf 161631833489447) (lf 9150485879449511854132) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 1157532867782803498) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930667) (lf 9224173771055123808298) (lf 68727060930667) (lf 68727060930667)) (lf 3457359)) (node (node (lf 130303739076749) (lf 9371909869724328706120) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1157560360003092588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549845) (lf 135255500439656) (lf 16980549845) (lf 16980549845)) (lf 3359103)))) (node (node (node (node (lf 40134926082057) (lf 9371648634557661675544) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105904783) (lf 8043744299713359953998) (lf 105015105904783) (lf 105015105904783)) (node (lf 999913480378728646) (lf 6567788562548890320904) (lf 999913480378728646) (lf 999913480378728646)) (lf 1144050661371592886)) (node (node (lf 221207) (lf 9372080983420424912926) (lf 221207) (lf 221207)) (node (lf 105015642841255) (lf 1107974028146950152) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1062927584767868942) (lf 14564368585) (lf 14564368585)) (lf 1056893)) (node (node (lf 121506572230805) (lf 9298239971626505338924) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341883) (lf 141303619682326) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 108861986488346) (lf 1827033) (lf 1827033)) (lf 3506473)) (node (node (lf 128104984289447) (lf 9150512902146787754038) (lf 128104984289447) (lf 128104984289447)) (node (lf 119310502125765) (lf 1157560356110778418) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135039063399170220) (lf 882803390882021426) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3211625))) (node (node (node (lf 42333143965709) (lf 9372026936926361485336) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 9372026969911710318676) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 134149546344456) (lf 14027448521) (lf 14027448521)) (lf 69827377979451)) (node (node (lf 14295670933) (lf 9297996775047603634216) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 17248124940) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253801626) (lf 8560090972305744085012) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 105014032031887) (lf 9150404811357684154414) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 1157516374705487908) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642313) (lf 97867541135396) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 1342130966965370923) (lf 8043708259921224646714) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246157188956235) (lf 141300532625478) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856946257) (lf 108864805060676) (lf 62129856946257) (lf 62129856946257)) (lf 3539313))) (node (node (node (lf 112711552966797) (lf 9371909845535072895004) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856883) (lf 9298276025712291807322) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573102740) (lf 127552744914956) (lf 990910679573102740) (lf 990910679573102740)) (lf 2072701)) (node (node (lf 972878685320454292) (lf 8855419032465845207080) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 103916399648939) (lf 1157552657113350158) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853197) (lf 1125990074983677974) (lf 14832853197) (lf 14832853197)) (lf 3408145)) (node (node (lf 1315079681447624741) (lf 9298113871936450363438) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 1157522971909570598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1117024664621220008) (lf 801732000519438374) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408201)) (node (node (lf 97318390292645) (lf 9372062984415078187066) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 901153) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056371) (lf 127556905664586) (lf 2056371) (lf 2056371)) (lf 3219847))) (node (node (node (lf 1187857) (lf 8043618172535514284062) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 137449759055994) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254427492550) (lf 90169483231246) (lf 135254427492550) (lf 135254427492550)) (lf 2089087)) (node (node (lf 120409073885339) (lf 8043618180232095678508) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 141297177182228) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 15570108438) (lf 14967070935) (lf 14967070935)) (lf 3359007)) (node (node (lf 12215189671) (lf 8855364995867386429492) (lf 12215189671) (lf 12215189671)) (node (lf 179226167328839) (lf 1157552658992398378) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727060930637) (lf 9224263843047671382058) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)) (node (node (lf 8707655931444491223180) (lf 9372026963314640552008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 141304022384750) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 135255768875116) (lf 136905641074869) (lf 136905641074869)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p28351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c5d64f1b867a1a9435589b10d4e26d478d89990afe2f7278fc6a90d4e0d5c1a886010bb2004400982829e373c6c19e8bdc9e370cf435286ab13621a9c4da85350a56160447e836d1e2f01741fe487d8d4e1a944da830709b61aac4d8843b047e054435489b30d360d7431687d10fa61adc35c86f50dc21e1c08b80850a36039409980631db221f209cc6a70d4a26d434d852306ba0d2426d83070a36045c19f813901ca050c43e49a98076015c408815113513c561b38ef99c821d4a4d6c53106ae3aca4d4c43b01110cf635286a913661aac35385310a56148c2cb833d090e123424889a91346265c1b5845d0733175423e433d8d561a9c2cb8ef90aea1a9435489b3136a1a6c298852b0a463c54053833d0bc617942f389a312e2117405b80bd06c20fac1b5883110a2265c0a784db060e0e6435b86f50fd6045433680e5097e26b43afc4af17950e6635286ab136210dc35489b3057a053c34d85310a461bac3af87d101aa0e6431584730c0611f44d4433d9e2a029c77c85750d4a1aa44d986ab13621a9c4da869b0a6a0d741ad8f1710a2053426d83071e2619bc19e82bb057a1fac3f988bb10621adc35e87b50df6171c08c8437087600ec4cb8811006e025a78bcf15014e1aac35385970b323be42ba86a50d5226cc4d8869b1e2e18b43e887d30fb21adc35c86bd0fd61edc3788f1b1062053c06c80171e12204478ec23f0876171a78dc6a70d4a26d434d80b50166268c4b884d31e330c043374f17857a0adc41880b312e13c5635586a70b2e1664352852b06ba0d4478a8f1710a2017c0944f179df215d435286a913661aac4d886a7136a1a6c298835d06ae136c183866f1e261fac19e82bb057a1adc45d88310f6a038c2e38037086e265a78ac6a50d5226cc35389b50a6214ac2f185e508c2268a789c30709b618b43378f118fa23c3e3f687ea9e1b037c4184f0b9c5206f2784c53506ba0d6c02b80969e0f1aa4782c6ab0ab13c0e3a88f019d0e059277fcea502ed3bf63858efb8f021d3a750cb4d1756057c386c70d1d420da277cc6a50d5626c435489b30a7e265c353859706da1a9435589b10d5226cc29f89970a8222ec29e85350a6200c41dc4ef79606188c57d4ef586ca3bce29d87491de31f743c84b4f97022b0c0e98b4e9ddf1aac35385989ddb14c41ae835701bd3bae17682609dd30d441a48e8505ed3b9e5c08bf3041a2daa772cbc5080e2ffa771c2f102053a5e29a8531001a00041dc46c38fba1b0a38cc7191d2e0df2770c27102c93b7e35586a70b2d3b76124816703593b6e24386a105620c84304833f0c563b0439f4ed98692148c0a24ed78bba0a9276ac51b0d1a1fdc3c14ed382aa138c76947318e6209d2769c5010a713b462ed82a89d9f0dac27283f88ba71aac2e9473d8e7a0cfa713c53b1c4e06ea766c5bd0b6d3b2e0c081ac9d93059c0d94ec78bba0aaa762c6bf0f1d3b0e0bd82a49d831ae43e94ebf8a361bd43f687848f171fb439647758d7a1e2c28d472f860a135e26b858503ba0f84397878d0ee91fde3fc87f69d7b128c31a45558aaa18da75dc2490622059c556caaf155a0d7a75cc2490622059c0fd4b5796ae2d641af4eb782ae3acc298835e9d6b059c188828481b7055c06d4aef86d60ee2576caed15de0d7a5adcb5b16ba0d7a759c15701c11b5e36b87df0ed51f963c087e49cdb14ec73681748db31f2c36c4eb185de072a757c7ed0de93ab619f87b90f761d023d2c7ed0f6919363e587e08c931f743d246478d561a9c3528a390b5228ca321c20d04262b42320c35b06a2004c00682048c771a9c352863b0c8619243268a628c771a9c352863b13ae19044f0463b8c8e18ec4ea4eab8f021d6a754c20b037d3a9e0ba81631d4b397c3874e8f8d561aa474746b58d6a1caa751c72b06ca3a8635a87509d3f00140fd4e9d8ae6393e1e08e4f037d3916722837a9d371ad438c4e998e320dfc74bc6b50eb93a563ef86d696772e7c0518b3a9d271aac35485570ab20e240c1837b02ea1d6c3c0871695430e3c1c98bb3000e2a82748c6ab0d52150c2a289ae9d1f150c2a28a4c9ca3394429d476d8f961db2746cb311d17028c5ca4e898ac214ea743c6b50e193a1670d8e838bbe2e52740c6ab0d4e39aa73fc1651cfb397c3914e778d561a9c73b499d8b6216a44ce4e7b8a7e2faa73cc041158539de0f485989ceb1aac35486a5136626bc2d3899e9ce70e842ab4e71841a06ea737c53b1cdb1c443ef87929cd70fac2cb4e698316058a733c21302f139960588b009cc714c4295800f0026119a730c2911641397e3ee87049cbb2cdc0518b9a8d9b1f743664e5b8aca396672483be9caf38943b64e558c1625b2729c609146d39463cc8e4d0781390e72183649c9f1ca4726c7810edd392e5a4818b179939263b7853b0d661e62723cb5303162fb2722ce330ed5390e3b48e418fba1d2271fc08b00f538f614c81769c770f541b44e3983aa059271bc53b06fe38d63c98e338fbe1d52718c53b1c4e06fa717c7cb0e4d1ac63588e2d8f2a14ea494c6a90d4e24a44ab85e712b138ae2c1858514b538a629d8e278e4e38963e587949c471c94710c7df0e21387e58e820d161538765bf820d17d5386e0518b309c3315842b68b809c2f2f841068b669c2b028458a4e13886e08f42a185c49c230d6c1ab817b035d) (q (ReplayFast.packedGroup 6 0x2b0c54b80030252216c01e8817005200ac2af47ed83ba1e9429e85771dbe1aa43528a1b0d4e28743558a170d3614c41ae83570076000400487ed152e29b40718581106a243c24a82bd009e18b440b87db047e10ec044887d8d7e1b9a0eec7a50a7a15dc76f86a90d4a286c3538a1d0d56285c34d853106ba0d5c1a8801711a600240718835092a0af40ee8817009e0134487885b0b022bf478980ad0bc60a344be41dd8d521a9450d835d06ae005c29888d30012038c41a82bd092a003401d87a510fa14f476f86a7143a1aac50b823f0876006c0ee890f00b2216c4cb897d0472179c0568b00932f0d442bb835712e30a0c47ec5d90519077634d858103ba171c5d687b706ca1ae43a787d30d6618b438585e702c5234e00b835706b615dc352887d11a606b476f86a7143a1aac50b85350a560d741a88205012e243c40b8581169e2b0c01e808110b62b84093821d038603ec03b487d8d52060c78287a58aee3b7c35486a514361aac50b835b06a21e94102887d11a6150474b8001009e27ac54a801d102d22ee00c8a9490fb15dc76f87a506a20d6c1028357000206ca3d2c5771dbe1a943548a1b0d4e28743558a1706b60d5c487858117d214fc2a089eb11a600c40d9472d9c6a14ea2bbc00b0aed08e635486a70a6214ac22f860083bb08e42c0830503ba171c3d2872c8aef1aa43528a1b0d56285c2bb854111a605a435286a914361aac50b85770a7e27ac2a088d310a2205c76f86a7143a14ac1ae8351121e1604561803d10b6003c09448518a6a0d741ad8035012d15de5ec86a90d561564352857702d625f2357c6ab0d5206742ac457797b23b7c35486a514361a9c50e86ab06ae0d242f3857717ea17645cc85d50ab22fdc0ce885116d515de3548bd90d560d5c1a485770bb217542ac819d054e014c12a8b948aef1a943538a1d0d56285c2bb86af0a75214615387558526014a357c7930d5e1d5438887910d5a1d2435486a514361a9c50e85e714f60c045ec86ab142e14d41ae835b0ab2155c0c181a9033a0e2404b8b6f102e05d40bb823f06ca3b6c5d8837d07422f02418c53b1cae0ef2408c3651dfa05823f6c6a90d4a286c3538a1d06ae0d442f185e70bca25f4506828d014e02f405b885b106a053426d83070232125415e80d90ec31bd43f686ea8e631aec3dc4721892a3c4a38ec35b06a205b400082048dbf2a34545838f15290d8e316839b0fae1eec3b1433d802604e600381b2817f0d6c1ab81af016b00140d840538d561aa435386a50d3614c429589b5136226cc78d8997086e124429f83630e3a02d4418814f057a014c47e82390b02171c3db86b90dda1d8405f80d90e420e6a05fc0bf00761a9405a88311e36265c29a835d06b6005c00d8097102102fe35286ab13623c6c4cb84370d5226cc29f86a7136a014c47e85810d3608e42e387b90d761e243a087b70d721bb43da86b70e5a1bd438e833d17ea179c4b88305016a20c415e814f06c612441ab835103ba056c14680a7017a035409c885080a71a9438e83630d5626c435489b31e36265c29f833d0d4e26d41ab835100a6179c4b886df133215fc5f48731017e0a32398c6ab0d52059c2af472186c2029c23346df8d4a1aa44d980b510620af40a78f1b132e124435589b1086e1cc4390803b00be015c4288811047e26a436f86e10dc61adc35c86bb0dea1bb43a087890272035a390c7310d4a1aa44d986a7136a014c2f38971016a20c415e86ab13623c6c4cb853f092210dc19e85350a560d6c1a883fd040a0d840ad8167073622ec3b3823d032a1afc39040538d4a1aa44d980b510620af438e86ab13623c6c4cb853f092210dc19e86a7136a1a6c29a852b17ea18b42bf87d713321aec3b187310736014c1b083fc8e631a9405a88311e36265c00b801b1e12204205ac3630d4a1aac4d886a913663c6c4cb853f09220cf435389b50d360d6c1a88f0d13463bb405380b7016a25c44288301056e18b443e87d1040a1adc0ad873093470d8c35286a913661a9c4da85e7134625c2786c71d06c61a9435589b10d5226cc19e86a7136a14c4295835d06ae23f42c08bf50bce25c405b84671d43001c071471d8d561aa478d85570e39268e05b8eec80a700ec35286ab13621aa44d98f1b132e14fc24884370d360af431687d30d7221f40a786e110a2014c408823f011121f601d86a50d5626c435489b31e36265c29f84910d4e26d434d8f1310fa15fc408805713311c762f1836308961a9435589b10d5226cc78d89970a7e124419e86a7136a14d42958be90b0215fc47e89990e3a0ff401d805700be2044428887d05760adc45d897102ce3a8238ec6a50d5626c435389b5067a1aa44d98f1b132e14fc5f4857f1332160447e85e306c61244298835d06ae116c38e803b00ae017c408885110fa0af4786471d8d4a1aac4d886a913663c6c4cb853f15f61a9c4da833d17d2160447e85310a560d741ad835706a2081409488511e1a056c35286ab13621aa44d98f1b132e14fc248869b057a02b431689710fae059c35d88bb0e3a08f400f819486c71a9435589b10d5226cc78d89970a7e0cf435389b506c6190447e8f210b022fa21b1c6a513463c6c790852b0a6a0cf435286a7136a1aac4d88f1b132e0d8c4cc83fd0d5226cc29f8be90b02017447e4f218d561aa42ab43638afe) (ReplayFast.packedGroup 6 0x81449081d9160d0f7e00283de87c30fec35981dc84eb179c15b827487bf09f435b86f50d4e1a943558a6909b605343f686a914ce14d41ae835b012e20643bc8a3f08b6178c2f3898d07c229ec01e892102ce0f7c4ff8997016e2c7a1efc7ed0d4a1aac29a835b06ba025c40c86a714d2136c0a6827d0d6e1bd422d85e30d52299c2f3898d07c229ec01f81dd0ef228fc29883df15dd0f8635586a50ef228fc29a835b06ba1fb404b88190ee61bd43538a6909b614c42958357014e26cc0718467107e0d841b581dd007e10d478c83e088b71aac352827d0d6e1de451f853506b60d743f6809710321fac37a86a714d20c1c26d869b0a620d5c337857508b6029c071883f015a26344d983df07720dac0ee803f1e331acc5408167003223a24d9c6a50d560d741ab8531014e038c41f80ad131a14d41ad87ed012e20644ff89971366059c01e892088b71a94355853506b60d743f6809710321a9c53484db029a14ac53d803f03ba0ff41b589ff163e116c5f14b1f8d4a1aac29a835b06ba1fb404b88190a620d5c0718a85003620fa3bcc6a50d5614d41ad835d0fda025c40c87eb0ef21bd43538a69060e136c0a686a914ce1a6c29585e5091a19bc2ba84d714f6115401f836107fa077226bc6ab0d4a14c41ae8357014e02bc26b49b38d4a1aac29a835b06ba1fb404b88190d4e29a418384db029a14c41ab81191502029c00d84d781c620fa1efc6a50d5614d41ad835d0fda025c40c827d0d6e1dcc37a86a714d20c1c26d814d0a56148c26b836106d6077401f8435022e0f7c0728e8507762b2c2618f1889af1a94355853506b60d743f68097103209f435b87eb0d4e29a426d86a914ce1a6c2958559155200f401f892103ba059c1fe898d0aea29b213ec6a70d4a1aac5348307029a1fb43548a670d3614d4298852b06ba0d6c37587d11e62263413e883f092a0af406b80d5002e029c0578097147e206400c801b11d227fc58f815b02ce248401e84d7077226cc23344d7846e0d841b581dd086a135a58fc69b06b60d5c1a8828d036626ce2f1853d0c5909f635286ab1e6226343e886a914ce14c41ae83570692037c78980b7163e28fc13e848d13660ac479549b386ba0d5c29880df1e260d2435286a90d56299c34d86290c060aa44d980529e631a9435486ab14ce1bac798883f1dda0d6c1ab83510692000c75b4f31856e053424a80ad01a93cbe0a784db015a29ea77bcef716013cb625f8a5c906b053c41a4f2b80a63ca62ea82a893671a9435486ab14ce14c42918b2108fa26ca793c7d50dd93c9629a835d06b601cc04a47ed80121a94355800d00163c2441f86a714d21aa453385310a560d5c1a887ed0bb21aac35286a714d21aa4533835706a2002c004800d050626342f382391e472d4c580826917392eb65d68bc08e7f1cfc19f47ed88ce0a3451f87ed13193c7e37687d50dc102f651f80bd13193c6e52880cd00a53c662578a5c9e271a9c35286ab14d21aa453385e50bce28fc05b898c9e1b08445b64f0986b60d5c1a8834900023ada782c4c10c7219aa77eceb3107d3afe75f81169db71e343784ec9846a171a70ece571cca0e3c70e8b689ccb2d8c5bc820d177d39861068a889caf2ddc5d7820d16c12eb654e83911761285e2a18a16973f2eec5e6840717d52e662f382b714da14543164b6f8d561a9c570c3cd0b2d29ee183811894db179c78c48d380221aa435285350a620ed442d86df14da280236fc8d30dbe2e941c98baa94db216c1ad835714da14c429a83b510b62f64466c6ab0d4a233429f8a7a919b1aac35288cd13fd2ad61ad83571d9122ee2a088ba8f13146c04286bb0f1126a637687d50f0d1aee35d86e28dff1fe437f47ef8fde1ae43bd8452906b03643b081188f931f7c3e44281906a000c140499996362e641ab834905522fdc14a805292fb0d5c1a482a491a71b7c1ca89988503077435586a906ae0d244be85590aae060c1c48edf0bb22ad414085d51766234c35782a70eaa2d82469cae117591ace35586a70d4a234c4d48a6885030774359828117ba2b8600489a386b60d4410288d313451ace0c186a90d4e18042258bdd03ba1aac35386a507ba2b841b3874f0d661c2c5b7816095c300240078aae956b17640ee8b99171a0f745708ab500162d0a570c1dd0d561a9c3528ae108960d9c3a786b30e1605842ec8b9916df160c2c28a6895c31aa4353860104fa2e641ee800915692a3604b881892fb077476f89ad12f929ee2a288e892fb0d6c1ab897d14db003c0d9497d8a6a14c41dc86a90d4e1a944cb8a6d0afe29ac501884311de14fc4be4a6d8a6a14c41dc86a90d4a2fa45d68a97072a23345004a1b97660f545ea48cd8a82233250bc01d152928364208609107527ae35386a50d5229ac3558a690a6a14c41dc8a030a7e006c54a49b38c1229424d8c6a90d4e1a94535860914ad26a62c1892693471a9c35286ab14d214d41ae835b06a2025c102881b124e01042c18ac291a71aac35288d293330e445dd49978d561aa42af86a514ce20fc47489ff0a8a25f600f8a94921f2e7c7308b7091a715fc2c2892090b71aac35485350a620ed42ab483588b63c7a3f6c5e71cc91e961b28efd02c515de35586a9034a15620eec7a50aee3b7c35286a7143a1aac50b86a90a560d741ad835103ba1fb4102890f0b02))) (q (q (ReplayFast.packedGroup 6 0x1a944eb852306ba0d24075814311050b6627886b905b20b6c5ba46bf8d4e1a94437886710ae191427886b997160b545d146b38d4e1a9432e44f58d7e1c0a278cb27167a0b5c59444d7966a2b0c0878afc8963150415d848d9d5a171a22dc0830d521a944ef8541118109f607880e9113109d61ad8351018503f616d81bc817b11f41c240b796d22fbc1498b9681071aac352852b06ba0d443f6808310d604a400180bd0fda03f405b8ac681fb1fb435286ab010621ac1a8852b06ba04a405dc6a90d4e02e405d8600816f02dc35286ab0a6a0d6c1ae87ed012e206405e852b06a2020c4358127025214c454e808115ca26b441f801b13fe00441fc83b508360f2c07e8078816f1a94355853506b60d743f68097103202f42958351010621ac094853106ae0a0454e80b711d2006477e40bd86a21fb4295835d0d4a1aac041886b02521a9c53486a914ce17942f380bc816f1a94355853506b60d743f68097103202dc3538a690d52299c13a898d0bce14ac3f6835106ba1a94355808310d604a41408be2816f07743f686ab0d4e1a94490859f0d6639e2041c7ed0d4e1a943558a690d52299c29a835d06b60d5c1a8834904fa02dc04b8eb7103220fc04181dd007e2a040698019154e23a41408ac70bce263413a84558b3e1acc561427586b60d440b380c39dbe0812041c5350fda020c29584d707f102de041827d0d4e1a943558a69060e136c3f686a914ce1a6c29a85310a56148c00b80c3147e02dc41f8495057a09d42f1845503ba3b3c1fd85750cde1fac35b87d10c52180c23e8a5108e60e145dc4455829a1a9c35286ab14d2136c183845b091a045c3f6835b06a2010c4908b6f08a909d635386a50d5629a426d8307002e030c51f845b016e20fc3548a67092a0af413a80a70a6214ac0038466891b1a943558017018628fc05b883f0d4e29a426d830708b61aa45338495057a09d405385310a5612342f18460891b1bec35e87f30d4a1aac3538a6909b60c1c34d866f0fda020c29585350aea0fec0ee835106b61acc22ac00504090f8659683db155509d60a684f4816f116c04186a70d4a1aac534830709b605343f686a914ce1a6c29a85310a560d741ad835706a2037c78980b7014e263408a86f70df61ae435e87330fe609d4337815b0aea08141f040c381061a94355852b0a460d741a480c301ca050c44e80eb1e59030e35286a90d56299c24686a714d21794041830709b605343f6869b0a6a14c4295835d06ae1b0441f80df014e045437b86fb0d721af43bd87f308aa19bc1b083f903ba0a041ee8ac681071a9c35286ab14d20c1c26d86a914ce14c41ae8357018603940418017096228fc360883f09e2037a360c48d029a0af405784f581b21d8408a44f18006020a258c08301861aac35280e50d4e29a418384db029a1fb434d85350a6214ac003845f08ba029c2f18281022a0ff437d85750d7a1fcc337408389622a4c35586a5018603942788a3f0d52299c1ad834906a20d5c13e8eb7107e0af424a808314ba12ec3538a69060e136c0a6869b0a62148c06981150dea1adc3e884f50a7a18b431585e30bce180c4c685e108fa096c78d44f58a6a14c41b783b889e31a9435486ab14ce0d6c1a4835106ae3adc41f82bd092a14d41ae87ed012e20643538a69060e136c0a6869b0a6217940578779022a1adc37b86eb0fa21ae406c862d0ef6006c29e845513fe0d841dc44b18d4a1aac1ad834906a20d5c75b883f0a6a0d743f68097103227fc00d8a92821b1d241b440c98a62148c1c1847a81071a9435585310a460d741a4808309e213d42778a35113a29440a3841b08f5020e25480c3021a042425480c301ca1aac352853106ba0d5c06484b101be020c41f80ad04ba26322fcc1fb0b3112c625480c301ca1a9c35286ab14d20c1c26d814d014e045437d86bd0fe612c43f685350a560f2426b83fc89631a9c35286ab14d20c1c26d86a914ce1a6c298852b0aea19bc1e485e30bca0fac22e8a3e8193030c072810d0a460d741a483cb0192020c08281470836000c46940838fda1aac352853106ba0d5c06f8aa7010620fa064c6ab0d4a14c41ae835706a2029c06f883f015a02bc4c68a3f0bf20a1a061c3bb04fa1fb435586a70d4a148c1ae83570692050c44e80c314ba03ac27a8aab096220fc0648053010602b44c686c1167a197412c8ed08d831a9c35286ab14d20d441a486390c8a276c12c82f681071a9435486ab14ce0af424a86a714d20c1c26d814d0fda1a6c29a835d06b6045437a86b70dd61e1406c851b002e020c54644b18d4a1aac1a4852306ba050c44e84f501d61a9c534830709b60534298835706a2037c0538f13022a2ce437986c10efe12c431c864513b60f7e2ec82f681871a9c35286ab14d20c1c26d814d0a620d741ab845b018620fc06f80a71e26045459c86fb0d7a1fcc1ef40c384fa1a9435583490a460d740a180c311391dce788862889af1aac3528011000e0db41b889ff147e135c58f445b813e09f21efc30709b61a6c29585230bc63c1213ec6a70d4a1aac534830709b605343548a670d3614c4295835706a209f435b86f50fd60f7c22d857514da19bc336898d0bc617941468a3f014e04543b98e8108b91dce07286390d561a94295852309861d7c52e445b8fda2aa458d86a50d561fb41a8835b07be) (ReplayFast.packedGroup 6 0x15d41b18ba4824f060c78340578d4a1a9c02a881b01961b0435e80170d5229ac38f812702e2069447782bb0325015601580ca8067005c01786a70d4a1aa4535808306ba14d4298852b06b6146428b843b0866206c50e8093006a00cc02b8055007623bc421892710de0aec1818835015e1ab2360c5350a62032c00383b28d7f2bec1468271131d1af604186a70d4a08f411f88ef006a206a35bc6a70d4a14d4291840d084e28e21f0c02f0d4e1a94298852b06c211441f041278a6a148c1ad8349024d113e01786a70d4a1aa453585310a560d5c1a8828d08ce04de4c785e91485032e35386a51406005c017835d0a460d240a3889f089e210c7908bed15be2c6409b80ca889f0d7429883570006037a065c14b0d4e1a943548a6b0922020c29f8437005e1a6c298852b0a460af40658a570902180c31587d30fae1f643ea87bb0f1a1e1c3b186f10a360e6c06c844f06c21ab605383e188ce290a093c4270456049a1ccc22b12dd049e35386a51472020c4b785ab0d4e1a9451c896f00d22b8a06bc78d0dc9013611f843b010900be06b8017009a14f409385e30d4e1a943548a6b01061aac34d835d0a560d440038001047204a4437814d005e280c2af8437092200b4014884310360af411f862d0fa61f5437087b701123c7401e85750e3a249a017c6a70d4a0d44093852b06ba0004094886f029a001400b804d0a7a178c3548a6b01061a6c1ad802f0056210c40d82bd092a08fc21d862d0fa61f5437087b701123c7401e8575040a249a06bc0d70a62148c1cc40d78d4a1a9c1ae8357024e14c407188430bb2175435386a506ae0d241f0404d824e1a9c35286a914d6020c1ae85310a560d5c1a880d702521ab407188430d6e280c29f8a950036013440d46b786ba049c1a8852b01ae3a5c09446ad86a2049c295835d01ae0004094466f903622ec47742d98a7e2f6206bc6a50d4e0b644c781270d5229ac041835d0a6a14c41ad835701ae19bc07183b91086280c29f8a95003e23bc0b581b28cdf1a9435386a914d6020c5ec863b8a7e1504501803111dd13c60b3828286c70f741fe8a1c81af1a9435381270bc61aa453580830d360d74298835706c2035c50184f1002e0d8c15e80df108513c604186a70d4a1aa4535853f06ba14d4298835b06ae038c54a88430036206c006809681af1a94353886f0a6a14c406b83b7001a02ea06bc6a70d4a1aa453580d708bf0aec15e88ef006e210a06bc3a3002e049c2f186a70d4a1aa453580830d3614c4291845f108612545ec854111de00d440d823f087613c4314860308f2295c06b8a1d06d6290c0578af881af053426c803f01121b9c37187470f761e3c377851b08e2035a278c083087608fc35386a50d5229ac24a814d0fa61f643ea878d0dc21bc404480d9007e02bc50e836b1485117e35386a50d5229ac041803711de15045ec42d98d4e1a94437826305b2117c4214363886e14fc248836288bf049c11c835d06ae14c475042d98d521a9c13185d50bb2049c11c86010d4a29ac04180ad15f614fc501836b143a3b7c16c43e185520f82093c003024e1a9c35285350a62117c1db8a0300221b7a22fc1270022216a22ac9b50c3e0f7a1f0c3df13690dc604186a70d4a14d4298835b06ae06cc1db88ef0503285c501427583aa2d32093c009017702ec0938281002209d213ec6ab0d4e11540ee4127824e014c1ab83490bb23ca213ac5350a563bbc1fe41278baa0d741ab853101be0d4429581290176178c04186a90d4a148c23e827507be0dc42c0812710da09f442f43718d521a94492891904fb182413e41278baa14c4291847d0bc602ec1a8852b06ba04a41ab80df04ea0f7c09380e50d521a941b88a55019a3bbc58d43df8d4e1a944d8827d14ad0dc624a82af029e020c352869b0a6214ac27884db060e0f84057866f0a8214fc3f587f30d6e1af43e886fb0c52045c3048919147623744fb803d0086117c428836b102d09d604186a90d4e1a9434d882b103e2104421883b07be0c1426d82b10b02121c3b9866e8177049c29a852b04ea0a0405d801106e20fe2278c4db060e19bc08a87f309af1e3437d43e1857a1c821b8c5310a460dc41cc838686e3148c1ae834908360f0c0a3810484eb0dc413a43df8d521a94506437182da004c11c42d981061a9c35285310a460d741ab834908fa266406f82a90afe014c4d88a57108609f60668b2084eb09d42ec86a90d4e0d5c1a882830c020dc411c41278bae0d241a883df0a560d441ae81270d4e1a9416c85d709e207240e581cd07c20f3435680f7167a18ec0f484d710de219c322885681ef09f4433885701ee212a356c5350a560d7476c80750d720e0c1b683f88c771aac3548b3d164a18ec59985590aae060c1c483a110222caa31dc63b01061aa435386a50a761e44356870502c2060c2a0845b14d6191453044d785b2175c27883e10396072404186a50a6a14ac1ae835b06a20d241fd82050d723b6411586af04fa135c59a427d84fa220c07589d689af2cdc2de8b3287c314ac1a8835d024e020c35586a70d4a077414083c90b2e1b0426b857f0d7e0f82360c0830d4e1a94437886710ae19142bf8bf88d7f298c07889e089e314ac29184c085b314ac29182d90bae130216cc5d70bb20b64295835106ba049c35f84f116611ae620d83ca89e3)) (q (ReplayFast.packedGroup 6 0x14fc4a34609944e16a451041298252182430386051275182635286a90252014c30489648dcb07342cc46e38fbe1eaa05bc35706920a9c05b80528dc33a640bc46c18a7e236a35fcb670d7b0a4c5ca46b7949218fc52546ad9cde05e2337c79b0a7518ee3c9853a8c5b1aac35486a70b0a160c2e3ca6511ce15144fe45c58c961914017451988ce28bc31f8a2c8a2f2fcc2038bbc893b0f341df44678d4e1a944df89c50c7a270a22fc6a703ba26ec31e89b888ab1a9401789670c8a2512227c8f30b4e23c21f0c38f06c90f7e56283db17e50e662d885ab01050dc65098a110b02241a1b7c53b1c6a0dea1b1c1dd0d561a9c50285a7120a1604503428187ea165a11ac94713e216a44f64137829a02bc15c80d8825324fc72a8962824f111426f853882331a8c2e240e1846a170a061c6a7059217f431940ad82aa04a2033c3070cd900ce161803280af054401f84d9023100de15e84950a3626a406a4033893a037a017c6a50d4e00bc4218eed000600ca017c033006e000c01980ad005e2c04002844e806f02b401786a70d4a0d74298852b06a2029c23380370252019a019c6a50d4e14d41ad835d006e025c40d8151015a1aa4535869b0a620d5c0708843057a12544f5853d024e1f543e986ed0c5a00cc501801b1516036405383e080671a94353835d06ae14c407088430a6a0d6c01b8097103602b44f586a90d56156435286a70a6a0d6c1ae8037012e206c05683570a62038442189eb076a00cc3548a6b0d36125415e853d024e1f543e9862b0c0618b402b81370a6a0d6c1ae80970a56148c1ab8351069206b410e818100ee01ec154814308360bb41fc80c3038504de01786a70d4a1aa4535816b1cc604da093c6a50d4e14d41ad835d006e025c40d80ad13d614f4041843b047e054401980630d3614ac37087b7010e3c7400c857511de0ff450e812702d2268a02bc057006f02b4000800b001200da02bc0ad005e1a9c352835b06a2015c002800303f6113c4938b53158e074c5c2427d97d608345b440578d4e1a94355835d0a6a0d6c1a880971036015c09385970401049e35286a7143a249c020827c80af14d41ad835d012e02b401986a70d5614c4295835106920fe41fe8057083601ec112838307721abc2fc40578d4a1a9c29a8057015b00bc35386a50d5229ac1ae85350a6214ac1ad835706a2001c0068013002204a404b828d01c621bc40d898f108602b45808a850bd2006c0938a4283271c640bb412786de280a065c21d0395019e52180af10dd019635586a91ce500ce0198adc80ab07ec1fc859e806701541ae853106ae0d8c01983a901c21a94353853506b60d7402a836300660ea404a881b0742049c01785310a56148c1ab83510692210c549845d0032019c4778285035a17740a3847d113e0f7c03289b502f625ba033c6a50d4e263c093805506c600cc1d483a1006e14d41ad835d012a206c01786a914d6290c2f48a9d010200245634037805e1a9c352835d0a6214ac1ab8351051a038c2278467131e210c0338b0080670d8c0938055005e1a9c35286a914d6020c298852b06b60d5c1a88033051a0dc44c7854111de06cc1d180370196119c42180678162290a019c363024e015435386a50d5229ac041835d0a460d6c1ab83490066150447781b3006a00dc40d8843028e227c032806712de28e4708838108a900ce05383630d4e1a941ae853106ae00cc421800301c100ce35386a50d5229ac24a80550502005c1d1803303250a0609386a70d4a1aa4535808306ba14d41ad8357012a06cc33741938d4e1a943548a6b057a049c5a68a7707120154041869b152a036435e83a30de22eac3c6871f0f7a171c2e282811d1205c43cc879103261e043ee874f0e0a0d942c1816086c70d8c04186a70d4a1aa45358a030a7e3c8454a812700060dc60178bed169a1a9c352835706a21afa1b1c6a70d4a280c1ae85350a620d6c1ab8017012a206c00d80e110850aee5728adf0c462b9a140cbeb15be1a9c352835b06920a045b44127801e049a140c2130731049e35386a506ba14d41ad81271036001404a4127800a002c35286a706ba0d5c29880e31086056c01780830a560d44094845f10de02bc0568a43131e119c093803d007e249c50e816706d623bc7838280824f0d8435386a50d5229ac041835706922a041b18019140623bc1b58ebb04f9015e35586a90a620ed450185570dbd015635286a70a6a0d6c1ae8055012a206c02b8011001e216c1b84057824e1a94353853506b60d7402a8095103614c4295835706a2038c094884310de0aec009805708bf2a9c54280811599049e0048055024d0d8e24a843b047e054429f801b01120e6c37387470ecd0aee35286a706ba0d5c29880e3108600bc29a852b076a119c5018a43003602bc5424127805e1a9c35285350a62003400583b5089e2eb450140558d4e1a943548a6b010618ec02a40cb805e1a9c35286a914d60d5c1a88ef716020a3457585dd131e09ac5784057805e1a9c352835d0a560d5c1a880a702520a3443780ad131d015635386a50d5229ac065845f01961af436083ad00661a9435380551036054400b80570f1a1b94043808905761ee43dd87d70de21aa4535869b024e23bc01b81a91086125406c862d014e113a15dc03b01061a9c352869b0a6a14ac2e285c70d6e) (ReplayFast.packedGroup 6 0x13041e584270eff08740c0477b8a62148c23c8535083e1e6c29585230c7212f4352884b0d6e101c1768bd50ebe1a04525475b80b22d9a38fc5310a4611e45f58bfd11921c7431185d917f51c7631c86a90d4e1a94295852314a6295431f863d1396291c38bc2ed09811c4610e825f03011bee0298bff0d561aa429a8523083e2f5c4ce8ee511bd1b864878e84821b1f7408646099e2a0dea28ccef906c911ee2b4856f17a1119e2068adc82e7084c56e405982e201640b9847a82db119c2e2816c82e7177402c40bf81061aac35380be82db1a9c3528518817f270431f8a3281732efc5e18bbb178a2394340808280b305cc02c81cb040e1bd40b8829502f21c5c3c0875b06920d5c15385310a4611e4354879b134e1aac4d280530dc20df42d38e7a80b318242ef85310a4611e40b88357069202fc155879b0e3e14ac29185df02e205cc0e481cb06920d6c11580b9097a02fc298847904c21e6c02c83c702da22e438e877b17dd05b65f58bfd163a0a6437d405986b60d4403a83c302063b7c02c816d040902e6295835706a20d2408482ab00b202e413046098bbe2f9c0b985df0a4614ac260853108f21e6c35b41738a62148c23c81710d560d5c1a48173054e3ba417987e70dde182410382950f3620ec370460982e23ba417985310a4611e4377834906ae0a9c3048399115518260b887e70a62148c23c86ef0e221e6c304471182e20d241ab82a70a62148c23c86ab07fe0a543cd86e100a616a44d241739772148c29585df05da1304298847902e205cc38883cb0792071c1ff8207017e22e43cd86c1116a2fba388c6ab0d4e05cc2cc85df05da097412f85d905a205c45f3877f0ebe081c05f816f115a14ec3c987950fbe1f2c38887e102ea1944723866117b922b62b1856917e505ce176825f038205ca3bfc5230a56130429884790d5214d420f8be70ebe2f9409488ad173e0e643bf8bfb0c46291a0b9c5230a56177c260891907922f9c0b880bf117205ca48cc5230a6211e429a841f17ca04a4456839917c111ee35486a50a62148c1ab8349054a11ea487c6a70d4a0bcc46b865c8dc30a543cd86e082bf09ac0af447b88f6187a478c06f0dbb1ce436e46db8f021b6a477c47306fd236e46d86f0916b22d4370471f980a2fc438f86fa91db2de45bf838f16ed23a635486a511d2394c02948e98c0a182c4cf48e786ba14d41ad80950002024a472cbbf0b7a2ef246fc8df0dc11bce35586f311ca15142a089ec91cb1aac3548a310a8627ba46dc8db0d8123862f2896091bf18144cf48dd85322c723e6c7af0f991f8e3d787e291b7182c38c48d98d521a945b48b7116e61a04041896d0a8222ba46bc4bb1d0923362f38f228f731ee451348c98efe2ff245cc5350a620db41d946098c121bba456c5230a56130429884790d561aa43528207115a2f9c3af8a2b145228bc30285a917f922b630488c517fd1d3e354874e8de71aac35486f2915704a45f246fb8d561aa437d47ed8d521fb23b3c8b9115a2efa3a7c74f0ece22ac29f88a28fdb1fb4463c8e10a7e2322462c6a70d4a14ac2918a27144a212c31f84c105da26f2460c6ab0d4e25542c08958913f227c10582131705227e7868b5c8d831aa4360889e8e4b38cc39248bb83aa06f245cc40b081a2eda45ac299162922ce1ea8e5a817302e4056471f8e3e2dca3e9c5230a6a018c2138bff177e2f443bf840910951dfe3e98bbe8d831aa43bf8e8f0d8122b62048bd0914f0d7429883570006037c01c489f8efe27d42a088c6913b0594437c53b1de21c12436c34906ae0a9c14a80528e3b1a0402986f10e3a2da23afc75f166121ae35486a5010629842a088e48e931d2457448678d561a9c0418a5b0c7e274242fc8430ead215e2b486611d12194432687948ec707042cc41738d522f845ec81730ec61d9c3a741738de21c640b98b66846b1aac352823490971a9c3528a25144e18f450f46b78d4e1a9435b85c5139e18f44e648438f961eb2420c7dd0e0a058241fc5690d02206241dc0530b4e269241ac6810ca520ae7798368903f15bc25783c08d6f1a9c35286b71391206632986b18d621f8240bc5691c6d1fb635586a913f229642a288de8e9f1aac354874e8fd72db45cd829116391f9e1a48357054e2efc5e28bc316c61ccc5c747d797fa1f4e2398b1c8f372ee43cd8be48fa328dc4ab85a91461182635586a50c12254a3dcc99b0c0e288a3d5c6ab0d52293430389a48f3711cc58a477f8d561dfa35ec56d1c610a5635e8b09121e0a545af45c78d561aa435385c682e71aac35381730b52239c31e88de8f2f3aac1bf477f91b23a3c4f9477b8ef21bc635486a501062334378854314011de63408be48ee714fc4a647678a82150c4a547638d4e1a9445788ad0c7a229a3b0c09915d91d3e4b488a90a8a25223a4c34906ae0a9c5718acf15ce2b4c399c6810ea91cae39586530e721f9a390c7970a751c6635586a90e323a444c9854113291c7e14c8b228e3b0a6458c46bd8d7a243a38cc6ab0d5222dc45c853f11651c0e73781768df7269445a8541134d1bde2b986a70d4a256c4ac863f0c7a393a37acb0d01422e3a379c8d511ae14fc46246f18d521a9446688ec8ddf2c740508b9a8ddb1a042dc46eb978a14c42918481164611cc14a899a82531aa435281288dcf1aac354895712aa)))) (q (q (q (ReplayFast.packedGroup 6 0x82c0bc498f87420e124c6c72d06f925be1ea883092cf3bcc37d4965893618ca3a2c7450cd63c3c3da496384d605924adce2d041638bc0dd4957831239b24a9c39306f9252e1ff838307121bea4a3c3b90a4211f24a2c18102fa04fc49dc2c10551249e1ff8830924b0cd40a3491987b623b6040804891af075445a48ab9c5a38bc0ea81bb040e22e472f88aa916b06440b048ab82fa060c0b0485b87fe0e1a3e1ce2f1cbe1f0a425c18302f91fe61c1838906c91f760c0817f040e060c3ee47e787121f7e1ff83828fbb06ec73e81608fab1c2c39487c28fa7390c1de47cb8d6a1f0e0b081bb0f83060c3ddc20702f91ee631187af8c761f2430847ad8eea1ff208dc11b02111eae1ed83bc896310241bf423d847a12c201bc14f006d1e9e0278e1c8f3f1a845cc478d809e23b23c0c04f16f904de247813681c31a8c07040678d3e019a3b2c04f1cc91d1e3518ec88d3b0b0476145558d521552315c6a10c55045e0a68116822b053408a468d8d3a1a32347c69d0d1d1a2e34e868a8c531a84314408982a20222042c151010903660a780d881ab053c06a466b8d3e19aa336c69f0cd9170e35185c28dfb1d1c37e47398f1a1d92380c78d0e011b4e39c86d28d971ce436546d18f021b42364c7810d911dde3dd8776814b1fe4052479d8f5e1f0a3ccc7cb0f4d1b3e3e586ce8f1f1f7c3cf46c58fbe1b123c3c7dd0f811e163ee879c8a771e6429d451b8f1e146a3c1c7870a351d0e3c2851a8e831e0c28d433f8e860cfa374c741067d029637480a48f2b1a042b485b88277052c09d413d829604f2043c151010d10a62b484288f231aa475e404d82a201323bdc2c71d69191e1cc8646812f056404b409182b20242047c159011d02560ac8094824b0554092409382b2024a0a3c153028d050e0a981428ba31aac2e845cf8d56173a2e6c6ab0b99172e35585ca8ef315cc1df47458d46384a071c15701c503760ab80dc81bf055c06f467d8d4e19f231bc6a90c6d1a6635286988c6b1aa431a46338d5218ca0a2c15302891a5e35286968d2b1a9434a46938d4a1a4a348c6a50d2119ee353867a8cf31a9c33c46778d4e19da019c15700651cee0278b788e371f5438d4733867e146c76287448e4f1cec19f471f867e1d1c3a2470583aa14ec3ca87910f961f7439387050e3b06f412b8164885315b42b08d94884714ec71287ac845b10a42908422844f089c1a2822c8df70f541b246f58d4e2ffc5a88bf3175e2fec57f866108a209c44c2465b8ad615845e744678aee216a02cc7d70325013e02785db009e177c37a86fb009e148c29a8059084e235c1e540598df6013c02c8467043a032c0be81c70cb60694357835b06a20f24399885b07da081238bce330e0d1bee233804f0bbe1c7c5f087930a6a148c20f88b488cf14c42918479009e177c29a835706920a9c2338bbf171e2f0c5b182931d0a014c487841f0f7239d42d386050f55119e23386e1009d1bae35386a50cba0bcc7424467809e177c31c80590d561aa43f385570ab20e240c1879b052a064a027c04f17710d7610281c6809f1c7429a852306ae0d2402784270df60d74154846717fe2e8c6028ae9081a1baa233c6ef0f36119a1aec0590df61abc2918535009e109c1ae852b06b60d441a48717078e0f2c26082ed03921ccc102805f028e040a399c6ab0d5214d429883eb0aae15dc1da47178ef614ac29184bd0a6211e45fe87d315c51bee37d86ef0ef22f9a37dc04f06920d6c11585230a6a109c295891907961c5c0e5404f80b20d7429a835b0df60874065871f038e05f439981a500ee013c04b46fb97ce1bec377877986920d5c15382950ef2014a37dc6fb0a46016435586a90a560d5c1a4884b0796130417681c90556155c2ac826100623b72425c3ff17ce2f842b4879b1c6d1bee29a8523083e1bec065883b0e3e1cce1ae8523069222aa37dc52b0a4612f429a841f06ae0d2448c86ef054e1ccc5b98ba3180a0a4c37d473386920d5c1538b671096101c5ea87331721212e298852308f21e6c425491997c21dee3bd8be691d321bc0b048b98f2214ea2d6c5ad0b46020a02cc059177122ae17681429077087403e475b85da072a02cc0590e3b177415d41018796040403e42bb9c2a2e5202cc83b115622e41e5805905762f9c25d8e5d0e3a103470d8ad28e3b20ec45588b907960aec5f384bb0a4614c423c8b3b06ae0d2415487b880b320ec45c83cb11560aec02c88e90eb6196c38e48e98e3e2dca45cc8ab0a4614d4213871f0eb520ee455883b00b20aec3f385350a46107c35386a50a6211e438f879317ce22e4179865d039612a447487b917aa15ac72848e98a6214d40bd8bd90de6237e1d988c5800e0eda45cc8ab1d1922d6291853108f20d5c1a482a90f722f92455c2bb0bbe2f9a41dc2bb17fe177c37747e78a6a148c20f853106ae0d245b68b7116ca2dcc20385df054e11e43dcc8e90d521a943dc47e58d521a940418a370a7e27c23b7c6530fca1dba3f0c1ef03911e4e3b3840715b51c761ae853506b6087403d81c302fa013c014809685771e6c15d871d0eb6119e298852308f214d438f84270ef21a942338a268e3f0d5c1a482a90efd1c7637782bb8e3e1d6c3bd85310a4611e431c85350bb21e4c0e5821d084e1e6c31c871d0576103446247938a6a14ac29182ed04be) (ReplayFast.packedGroup 6 0x66c0be40e38eee14d42988523031a107c07188c504690e6e29a8523031a107c02786ab0d4e2a542cb85990bae2e141fa8eb91251038e2b5818d0a6a148c20f804f07122aac20380e30dce2a545bf40e39556101c3bb83610a6a148c0c6841f009e191c2178b7f04fa05f4071808314421f92071c04f16fe08241078a770c8e15d435486a50d3614c41ab84370b521d1c51b87bd0f7e1ed43db84910e723c3c760839b0f3e005c4c088d3156a038c48a8837060a0af438f47e597e20d441a48083017e1a0417a85dd17dd10be29a8523031a107c3238aab080e0e242b58777009e10bc1c987e50b5228845618acb8c7a3942561c6ab06b60d445c58aa5042208345748b731c7e066c56581fb16b2074c4884abf879a20c2510c6a90d5628c402786a70a62148c2cb85990bae0fd42ed8eb908f225fc51085e70c0a3002555c3890a6a148c0c6841f0d561aa45dd8aab0dce1f942d48a31157e175c5e085db0c462f0a55fc04f06a20d245e28681017e2f0c2ee82f495571cec2b58399152b1aac3538a9492930e6435586a90d4a25a42d3896c8f4f2f345db838f174d1dde29885350766148c0c6841f0eee08d43c6856d0dbe1aac35389491c7e1e9c54ace29151b1b940dd47a78a6214d41d98523031a107c3bb82350f1a14ac10887a714f60e3c56f49498a6a063435586a70a5623d61fc8596905b2f145da838f17e11e9e29885350766148c0c6841f0eee2eec21782350f1a1b7c02782110f4e2b640cd8e3f00a91dde0c6804f17062ebc5e88bbf17d60e3c3bb8b51105a0d942b98ef2905b1aac35383cd07ae167c0fb8ac48eef013c5c1818d17a215cc3bb886f0ff71aac35386e502c1015635586a70a6a14ac1ad835100a91dde0c5818302fa2db2227c74b089e23d23a5c3990d561a9448885a9122910461f983c6831b22940c685310a6a3a041d983bb0d561a9c2cc8597039a0f341f9882d082208d43c6856d02fa1e9c465442f8e9e0e6437944118a6214d41d9804f17062ebc5df8beb158a0e3c1b2874f0de21bcc3a58efb09f60c9c367853b009215c421780690d1e10443bb87fa905b0d44027835b105908d635586a5046a0e644a485a71299232e0278e2d0a7638bc77d81bb16ee1e341b248a59d02013c35586a90d4e14d4298835b06a2155c2cc85970ab20ed41f981a903f5228e0e988e8831b3a040c6804f0d561a9c1ad83510b32165c1f9882d82d207ea39bc73702e906365b7853507fe013c29883b302fa063454688cb16fe09f445288a3105a1b7a465c5310a6a0ecc355874f0de21e9c2d488ca951b2ebc5df8beb0a330e3c28c4a639df20dea0c6c04f1dbe0634416c3f30d561a9c1ad83511d3e166228cc51906f51d861c78ef4831b013c0be85310a6a0ecc5468aa915561b7c1ad835706a20d24759800f0ec206345bf8a9514c62bec13e80d310591d861ad835706a20d243b08b08957715b41b7418d8e9e06347304aab95362fac0c68b6c95532cfc5a68b51168208343a74a8d951a2a540c58a86951b06240c88b689517091c2e74145866e0512542c5bd0b162a063cc8e2c94f72b5456b853894db0e242ad4a6980fa01e4122809694cf101c1de4a6396322c5c1af4a57827e088403e47718da61dc252ac0a119d1294e188824106bd2946625845118c9292e55f8abb06bd29265988b2f06bd291e04c8ce894870e8c0d84a3f8142340a51dc09d198128e60c18a358c42157238ac7cd0e2928be04d8cca945b028c62b4a2b8bbe3212514c409077928962208382944706740be49eb801a318a4ccc00d07f5252e2288e3a8ff3075c476470593621dc22d8c9990e0a16c46a3840712de350c716876d13d60ef22d8c9990a763bec4a58e2d1c5e266451187050c761e3c4cc8a251a6a081c0be8183145211a43fc85b09453263c1c28d4d071226f2512c9990a763bec512894b9a86252c4b74a2593321c141068e29144706ec3fcc1d70ff1287e2ef8d3e939f101c47749998e0a38b43b681d50f3238bc0dd899907aa08344e787c31ac1287620388ef19f1273e3828e2d0eda07543cc8e2f037626641ed820d0f86273a50bc333045128360bd87dc94070b1431943a5874a0e0a382c70511563542500c09f19b927fe2ef8d9a93ef002466049f39b5227c60508cfa93df0274625474587aa1d12382c7051aa127ae1ed87f9801a31423a2c96f0a760ffc77d87f88e0b18e40ea870507aa38b429d88b90eda1e6477d8e5f077e16342c5836506d205940b084c9060217ac3a249e18e521f9e77d8e4d06ca1f9c1de49db99ca275e2ef871d8142356a382cdc71172397c2ef81d50e3a26940038705184d1c760ea8d5b1c5a38bc38e49cf801a314a4e6c3890705272e29d84090f2d27262038830937f111c2e7467f8882173a2d8ce2d0c7638bc3b687990f9206ec0de820705a2060414786130cfe16c42d489bf078127160c189bc938714bc23e49c1893611f24dfc4a90cba197c2c449bd8b7a152a4ddc19f02f9047e08f8104936b1b6c39447c39c5a1f0c45c49b38b7a18ec29d8e2d0dc6393471787990b6a0efc0df85870cfe12a4168865f0cb926c635a81ba93530e741c149a787420e0a4d2c18902c1268e396899a933f08440dd499b880e0dfa1bcc40706f126661de85ab0b15265e1058995853205e239bce2303751c0638087369327)) (q (ReplayFast.packedGroup 6 0x1a9c355859708aa0fac5e983f5158e2f842b580e300ca02dc0be8599039a0f341ad83570746214454e81b31cee2e140dd87290da2393402483bd01020ffc03d8ae485b3115407180b702fa060435586a70b32165c35485e30b42177430e877b070a0dac16c896b125e17a44af42d985b217922d0cbe10b421fea2f2c83712b916862f186a70d56165c22a80e3016e0604147817d17c216642ef877b17ca019435486a70b4217944b545a180ca16842f2c62317b1168635482d90d5625a44ae85a106d61c841c287cd08d2184216cc5e505b111560298ba885b317ac49641298bc6179c498825b0ef502de02986a90d4a14c429582d9005e25b405b85d511a6038c0328bd900ca1aa4352896d01060d6c1ab88ae816f1aa435282d912da020c02980e306b60d5c05b8bb300ca22bc5f740b782521aa435282d912da020c02986a70d56165c071835b06ae1d541f5806508aa02dc457c5410a7e22bc521894c88ab14ac29185d9097a2f8c35486a512da00bc2f3862312622fc412e84548eab1aa4352896d005e14c429587550bb2234e5d8845d11c11d565b0835706920a9c3aa8b8c82530b6402983570692176c2ef8129054e2d845c6875517650b660298be10d561aa435385310a560d5c1a482d90bae176c2ef82a702522d845c68bb308ba2ec414988d3127e17944a041298d4e1aac2cb80e300ca0fac2ef85db0bae2f841e6859902522f4c742856b122a2a545c2412986ae0d24153812916e22da446c8b64825307343548e8502522e445ea8bcd0526188c49f4129922a14c4291856b0252389c5c3491585e6072a46cc56b0c46252441842d997c20b642ee87fa85b30d5c1a482a517c2038c35486a511b2187c48a82d892530f0c25e4915972a2c541488b6685b31aac354893f127a169c49b83810aae0b6449a48d98a62148c5f2812988fa04a2469c9a10b5224e23decbe30e9f114457c405380a60aea321c38502e718743a3405d973a027458040538d4e1aac02e805317c2166407185dd0bbe1ef420d864303d2072c12f825d0302234c3a7817316cd234e0c086ab0d520d6c1ab81af1d960ea42ab474f8a560d84298845d1e0e23643fd874e906f179c49547fb97ca1a045f3474f8d4a00bc49888af12c217ac723464381c601743de841b0d4e1aac2cb83610a620fcc5f085990a6a0d6c1a881fb02d20014783817d0772190c3a78bd88c870d6c1ab83510692190c3c98b5a8f872e2c3408b868f7b0d8402e87b58a4614c407183830bbe1a9c355859707e6166429a852b06b60d441e584c10eb607ec38cc169000a3c1c1dc405d86c21aac35385990b2e14d4295805c80a70d8435586a70b32165c29a852b00a6017602e83f880a71a9c355859707e617641b080530e321d261ab8351050608e238cc0e3017617642eb86ab0d4e0d6c2ea836117c2165c1e686a906ae000c3de871902fa060c0d9855707120d943a88e870ff61ed45ac47198a6a14c41ad835712fa06b478383b90e321d22029c6a70d5617542ec85d717c216640e680e31cee1f0c14a80528fcb2c143408b028f8705a40be474997e21a045f7405386a20d2417a86ab0d4e25f40298749126624f44a085a10c7e19bc4d88b8a8e93014c355889f133a106c3a447bf8b4214ea3dec28f03020a523dacb550d0202ea3a3c5310a4611f2389c57310610a0677f8160831b18ec3c7854c81c71aac35480e30aae15641c48183031a2efc140805996da1d1c38980588e8f1774377471396da23745fe4437809e1d9c3da4281809e1aac07186a706b60d4435782810bf108d60e98840831b038c35586a90aae0e240c685350a46107c02786a706b60d443898437046a1abc0fd859f089e0f343a386f7880e1bda3a3c73b168e074c55b46f78ad60e6e72283bc846b038c35586a90aae1c4c2ac8183071208d41cd856b0d561a9c1bd87570eda2b841de439b81c61aac354855903061c4c21b818d0e8e08d42b585350a46107c3b2839b0ded08d62b586ab0d4e0e64203873b046a2d8a3dbc40b080e2b623dac89f1d251e4e108820d159d1bde39d87650dee2f123a3c6a90d5615642ab804f0a6a14c41da81a900a910de389856b0d521aac07185590aae063429a8523083e013c1408793035238fc3da86430e8e10da3dac0e30d561aa42ab855905021e4c29a8523031a107c71f87130ad6013c1ad835706a20d245ad8acf04222a523c9c6ab0d4e14d4298835b06ae0ed40d683f503ee167a140c6ab01c61a9c14084668e271aa435580e30ab2060c2ab83890a6a148c0c6841f009e0d6c1a88bb716f61c4c77781fb0f260e641088adb1c7e01ec547807f004a1e7e1bd86cb0eb91e4e1a8804f031a038c389835b1dde07ec5db85350a46107c3a38b65001a119a3a3c6a90d5615641ad835702e23a4c0d68e3f0f25113e35586a5089d1c4e0278b7b0ada1aa4355855903061a9c3578b65041a08d60ba87131c5e2a32071c18d0a6a148c20f804f0d561a9c1ad835101c62dec5e8856d0e8e16640e681fb046a10bc5b28777841a389a11acbb7179a14d42988a8f076e0e4c11a47478eee1aac35382808e73074c3e140e381c62fac3bb85350a46063420f853106b60d5c39c8ae30ece001c00983b703661bca39cc777001a14d4291818d083e01ec1ad8007012d1b9e25482d10cb910de54a873a885f) (ReplayFast.packedGroup 6 0x7f202ac5d905e9014e11c8bcb00a6066c76f83cd124e014c02a8389070a148c298856b0ade2ffc2ed847c87eb062c0ba43a387121aa435385c70a8614fc475419b939a0152029c053040e066c3e1873a8337115402783a300aa08e424e8b9f06ee101c1c78393175e2a6c38c83f500a60d6c027805507121aac35385310a460d442cc81fb03361d1c360861d0901127602982070d561a9c24e85990b2e07341e68704893b115424e804f074601541c486ab0d4e0d6c1a8878d16fe1c641fa839315121bcc0cd85f8893b08e429a8523083d11560278754874701541c48f2080ab1aac35486a700aa0e8c2ab836d0b2d0fe6138816287470e8c5ec43c383a63b8202ac3c307f2127422a83ff00aa0e0a24ec3a307f2115411c8b9e88ab0e8c1e183f916fe08e45e6857300a6081c35586a70b321e6c2cb43f99dbe0f341e187550d5e1aac3548559030608e435384550b32073424e83f9102215cc5a4449d974e15cc5bb44559dbe0f3435486ab0ab2014c1e1875502f61abc353845516ee2d1437287dc88ab1aa435585590eaa1abc0c186a70dca014c10383f91d4606ea1fcc81116810f0e11c86ab0d4e14d42958eef0b2e07bc1fc43a384721aac35385350a560f0c3b187e111ea0f0c3b18239093a16b422a853d10a239dc027823900a614d4291835b06ae06bc0d9821d074620da3b1c76307851d3e3de8bb10e9e2ea22d6c52b0a46176c25e43c38b5a12742ed86ab0d4e16640e688a507862df2452c053040e2e2c2b98e2690db14d429888de90d714ac29184bc90a3116c5f34837884a0e0a416cb7501422c2a382c5730e091f460c58161097f3a940ba449d893a2f9c2d6853d0d520d6c1ab835117ca175c5f186230fa22df40278e770bbe12fc5a58285172a09ac4bb83a3152606cc0c888b08fa3014c10387c38ae62a5225fc2390a6a14ac2918edf08aa0fe425f87b585e61f822d6c239179512762d6857109391e6e1e681cd0e0b1c141de47818c462f4a22dc78108b51d56029835b0692089202ac2391d2e01522d6c5ad04721aac35385350a561d543b187e111ea0db476f445b88b61714435476380a61aac35387628f031aac35486a70f02171431e89d913ba150445f47818d4e219c3bd854111c618fc45e477b8d521a9c52f863f13a51d562d686390a7a2e1c3aa8b8517061f0c3c08e9701751dce35486a514c217144ef475584722dec2b787550d022e0a3aac62300a61c8431d87cd0f1e183c2a6828f03061d1e1ad834902fe089238cc6ab0d4e0d6c1a8859f002600340fd45ad8b5a1d1c1c245ad84721e045e583c38ae214ec3378e4d0d6a0f0a24ec053040e2a521e1c57100a6081c35586a7037606fc0e685c5093a167a11cc3c3114a2f6429185ad0a620f0c23c8e810472229438c853507661aa43aa471987862ee41e188a50e320e3c5ec472b97d60e3c5df45ad8786013c2ed872b0ef61dcc2d68bfe8ee70f0c027872b0bb62294740877b105a1dca3bdc5690ae22e0a3b9c3c3009e176c5e28b8b15762ffa3aacbe50c461e6c4fa472b9d020f0c4528053040e1aac35385970b320f340e688ca8e333a045d443c39d020f0c5d446ef9df61efa370c5690a7511ee2b681ba8787014c74085350a620d6c1a483c31cee08a4112841b0d5e0e0c00283b8878708e45f086ab0d4e16640e6859707e60f341ad835103f61b8423d836507120e0c5f383c308a911ee5a582390d4e1aac2cb83cd0b3207345f086e10ea23a1c770816502c209ac0c18f071d062c145f888b508f51b8631c85690dc217745a586a90d4e1a9429d88b91df6397c1b481650bd217ac3fd8a6a8dc322e472f8b4b12c62e522d0cf0306c908e62d0823917c51ace755837a8bcb1cac0df42399d02014c35586a706b60d5c1a883491dde165c2ec85d507e6179402781fb044a003c11c8167055205fa2f2c6a70d56165c1f980bb0bca1a042ec86ee8bcb17545f245af81761fec37745a197c6175c5f3447b80062a9222ac0530d561a9c3b186b285b307bc0e34139841a05d202ac6ab0d4e14d4298852b07f2015438c859e82533c3c3a141019de60d9a071c9490d561aa435287d0816f1f343904053816e038c22a80650d4e1aac029817d0b320d6c1ab81e9027102de35386ab0b2e11542cc835107ea0d6c00981fa80a702dc0298be10d561a9c2cc859701c614d4298852b0a460d441a481291cae2d840f7821307f229ec370841b03961ed408082f682532f8435386ab0b2e0fac09485df08f60b645b341298d4e1aac2cb83eb17c202dc1cc83cd0252176c23d82d910622d9223dc56b08f62f5a16cc0e300ca2f8405b820d0d4e1aac2cb83eb0b421aac3538599039a2dec0f488b91c9621045a441298d4e1aac2cb80e300ca0fac0948be1016e0e641e686a906ae0d24153886d0b5216bc16c85e517222d945e682930c4626ba2f2cbe10d4e1aac2cb83cd016e21b41cc85af1061168635386ab0b2e2f8405b8399157d0b664188bd4825304a40298ba901c617542eb8be10d561a9c2cb83f50ff602ea094c6a70d56165c0298bb107d62f4c5f080b707320f342b58830816f1aac35385990b2e038c35486a5016e06040be845500ca0fd416c8083005e25b405d812917da16843b942d985b22f842f285d70baa1fea2f2c0e3016e06042d08642867b0d6c1ab833c8b43))) (q (q (ReplayFast.packedGroup 6 0x7f4100842f1c7e1e4a059c19b11850156027802d00a62f3c5bd856700aa2f540298bcf0c762f443c785bd0a8e020c311868117a6175c5eb4055809e2dec0298bcf0ace00b4295852306a20d242ed85dd0c762f5c17a84bd17a21e3c4e2845a805b015401685350a46107c05e84fb0a7a02cc5db8393099502ce0718207009e014c70c86ab0d521a9c0598517080e16f439d8a651c5a26cc7178585037502ce071820700a61aac3548a310b7a02cc5c040bd80aa14f45df872b175e0e4c0038a9a80ab01545f383890a62148c2ed80bc816b227c57140b38ae61a9c352866f0a761ad472681bf0dce0f02016c05500a60534064802d098614fc04180fb09e6151402a83890a7a1a6c1ad8357016602d453e8b73052a06c455283a3099a06ba14acbd7060a249c1c140b589521a9c352865d0bb614f474286ab06b60d5c1a482f1054e0a5405a88b6860b001c12c41af8cde3a6c2488545072e1dd473681770ffa0c9c2c340c9805a14fc07d84a90a7a151402a86ab0a6a0d6c1ab81af060a0d742c480c9135a20943758aa50036201c006809686bb0e24016853d06b60d5c0d788a709860e242188383060a014c1ad835100e6022c1ae443181f600b429e835b06ae06bc1d184cd0a7e020c27980550862162400380c9805a14f41ad8357035e151429f80530d5614d429583f70192233a218c53f09221514355869b0a6a0d6c04a880702a210e43ba87fd0d5614d41ad8095100e020c02985310a460d5c1a481471d6621cc412832900361a3c54b8a87150615841098e6c860b14fc016853d06b60d5c0d785450d560d4402981fd11420e8c1828083071214d42958349044a22a45548ee7064e08bc0ea862d119e10c400383f6886329c407d83a3099a14fc04184f30a8a1244355869b15120e5c39989ad057a2092192c05306b60d5c1a8834917f22d5c0ea8b8a805b130c29f808301f613cc2488545071214f402986ab0d3614d4291835b06ae0d441c1802d064a10c40d981fd074605f445084cd1e4a171c403803b02a210e411b851b10fa0214031842488630c9401680fb0952015421882070b1202cc278458980a60532278c6a70d4a162432e85d70bb60b442788e31170d1626552839500262ed2218c4c303020e243214325805a130c1c483830a7a0d6c1ab858902fa06cc0b481c6805b130c1c4838300a60d6c1a88005005a1624000835c805b00b429f800501f60c940be835106b6014c0fe808309e6124435586a70d3614ac0008003005202b42e38809123e23cc414884f02a210e411984cd064e0af41838732864b14fc2a2800506a20d6c02981fd005a020c07d84f30922015435586a70d3614d4295800107f6171c48f88a110522424266817b029e10c43ba88fb0ffa0c942c3c6070d1900b62c3802d02fd171e5a785c71682075c55745c783aa076455945898a6a148c10e84248b0f0e2432184c38986176c27dc05517cd130e02a8be70bae130c278c62317c5132e3d38007151d130e5508bc281f7015402980fb029b2fe402985d70bb62fd43118bf681f714fc02a83890a7a02cc07d85c7117219242c3833d019103ee02a80b30a8a14fc29e80fb0b0a0534064430387aa19bc29d86b51c9a06ec1e08399175d032602a80c904b32f5c1ea8bb4819309641ea85d70bb603245d842598bae176c5e980c98c46286a059c56517ae176c2eb878117a9015602a8083093a158c064863d016603ee72c8bca8167032402a80830c7a18e435586a9016621ac52c40b3819212742c2866100aa020c31e86390a7a14ac2918351069215140a680b301ca130c43382f70bba176450d868117f502ce29e8055019212742c28545029a158c04180b309f603ec0418acb174d03ee24e853d00aa03242c28545029a020c0598683143619841ea85d517a502ce24e853d00aa03242c28545029a096424884310cc61a6c3a180b31d5e03ea12cca7307aa29d20a6c0530d56190419e88a081f714ac31c85230712015424e8083019218f433186650a8a12f429e86ab0fda218419e811707ba0f6c5d340b3893a032433184910d3610c43ba85450b0a198402a80830c7a18e41c4853d0d5614c42958523016612f43f6833d1436181423e8a4481671f6431c852b0a46180c31482bd05620adc25e86ab06ae0d443f68867123620f44d589890166096427840c9893a158c02a80830c720e2429e86ab0d521a9c352869b0a56148c1a883490b8e299424884bd14b61714279875f1172276407286490b0e162421884cb039a0cf42fc814d10d203ec44d80c90c3e177417a869d038d05360a6830300863afa064c69b0a6a148c0a583290e821bfc09e8063084a03222fcc6ab0d4e148c04186a914ca14c450d860508fa293a27ac4f50a35115631c886a80ab2f2c1c485430a7e11542fc849d0a7e16f4330860d0c7a2fec31c83510692015431c852b0a4612f43bd460d8c7214ac291835106922fec2ec82f5097a1dca2fcc49d0b7a1984027856f0bf22ff430686c116da19bc74d88dd02ed1b060c08385051e11a43d7460d809e14d4291820707061094736821d16d917e62ea8bfa8b5b1a043064455979614fc29e80530d521a9c29a852b0746115424e858314320cf41fb445588aa12760298bdc88ab15bc29e85bd08aa1206540858c88ab0f5419e8bae84731e1c45c419b82ce) (ReplayFast.packedGroup 6 0x6a635581dd064e0d7450881c10b52253a0b3c0590a6a14ac0298035005a01941fb86ab0d52155c1c48bcb0d4e02d45d486fb03ba18f477d87bf142903ee0e686ab0d4e38ac1934059893a00d401680650d561aa42ab8389179615bc4b38bae805b2f6401680fb0a5618e429184bd1796014c29a835b06ae0034000800b00b20de41fb81b30c7a02d40b340fb979603ec2b7805306b60d5c1a8834917ba292c1ed8e5881f7014c29a852b07f62f2c35586a706b60d5c1a8834917b22f7452583db03ba18f450a80e38b7a2f8205ac05317ba0f545d440598d561aa41ad83571d2e000400589fb13f206cc2a088c680ab0b6c0df4035816a038c0d7817100aa013c29a852306b60d2420f822500f600d45bf80fb00b100d635586a906b60d5c2ac8557006a06b205ac1af02e2013c5e585350a4610840d481b1016a1cec21b8ad0816b013c0b8835b0692088c02986ab0d4e02d4749895512b22ef42c0840483632f2c3db876715c506a602781af02e20d6c1a482230a6a148c21080551796014c5bf8be9173e09f4460839a81c706a402a81b1009e014c29a852b06b60d44436800b000a004c1fd82010dbe038c48141a98d561aa429a85310ab206a42ab41af8a6a148c20f81ae835306a400983b48363014c5f48bcb07aa0f6c0d88baa835f06bc118829505e20c921cdcbeb00a62fa45bf835b06922b7c114821108610c96029805517d2013c5bf8bcb0d5614d4298852b07ee0ecc5d583d503ba1c1450289e30b521caa178c2950462014c02a8be9009e1aac35385350a560d6c1a8801303fa244c488857f1332241214ac055173d08c6029805517d2013c5bf80fb03ae002c56040e38a6a14c41db805300aa2fa45e5852b07ee2eac36f80e2835f06bc5e5805316d60a541ed8ab10d521aac2ac834906ae0d441ad804f16b608c40d485350aae14c41d14295835e2d8c35486ab17960d241ab835106b6013c5ad85570ae60e245b68407073508c60298b6b0d561aa42ab83890ab2060c1ad8357167e06b40ea83ad05e22d820d7c04f06a20d6c02986af03fa1aac3548557071215645e5823107b20a5428b8325035e0754506844e864b0a543b380531796145c35586a90aae0e242bb86af07b208c42ac818315362d4457181d502c21f74383817b0d8a009403f807a852b1aac354855707121abc1ec8bcb0462013c1a8835b00a607f42ac81830d4e0c945f98b5103aa244448981610afe0a52192cbcb0d561aa42ab83890d5e119c1ec8231009e0d441ad805303fa0c945de837b0eae38bc22d800d0b8d0c9623383610d5e1aa435585590306013c19287570e120f445a381d502c10f4635586a90aae0e241bd432586a20d6c02981fd0d4e1a94717876d077a0f041ed83d1095210bc16885c50cba0c9422dc74b037510be0df81bd045e191c0ea872e87b32f2c118804f0e762e0c203836e832711cc14c819280b301645e58055085e15cc35586a90d4e1a9429a8523083e10c413e87650ab2155c0c1838907b20dec3ab8e2f0eda06f41e082d10952171432e8b7287b306d470f820d07b110c635586a7080a256202cc055179615cc35586a9173e15642ab8183071201645b187650e6d01662038058885f014c5f48bbd0a2e014c5b581b51dce3a4a202c7050afe255205ac1b50f2602d21ecc3d903261fac14c85dd17f90f6623483d90fad0f7e16b8e3087b31aa4352835706923b5c30f43a3801a0ed21ccc4231d990e5e4ea80e910c90de61ad835700023a5c0d986f086e312bc16d8e9c86c7160447b435d8d4e0774509863f08bd0c9e35586a706e10c161a4835106ae0d6c5568053040a1aac353828d154e09c4181c8f90b06262a178c3d510210a561de8e4d0e1509d645c8e5f02c509661eb88308463014c2b2865b17e506c60068ac0835f2d242038b468337108c3ca40b7816e16b20b3c6ab0d521a9c50a88d10a8228620a6c54302c103ee029827517d103261c7836e817f020c2bf802e817b39bc73340b98c7a220a059c3fd0791015605c849d00aa00b402985350a56148c20f80b307f602f405f83db156d02f6027835b06a2014c100853d0d5614d429880fb080e0d8c06480bd076d03ee1ad835100a608042b286a90d4e1a6c56283df170629e441881d703ba1004202890d01f6242a059c00d016503ee33086670c4618943d6868a817b0f641e8856500a61aac35486a70d360d6c1a885bd080e020c5188a330c4e18942c285e70cd224444bf8e2d0c7607f40b388431c662354766837904620c9c05e84f914e21cca05fc56500a61aac353873b11ca2efc50a8a050cc20e644d98ee4817302e40598055093a159405f83db001a2b1a05fc0bf178103262de840713d902fe418840717f502ce02a849d017200b429e80530d5614d4298852b07ee0ecc0598bb107aa27942de8bfa816714d4295805307ee14c429e83b3009e02cc1ea80bf16ee159435386a51c5a0c0c71784a9037a0b442e2865d04b102fe35586a7019102ce02986ab0d521a9c1ad835113ca27a44f380bf0bce150448180b312e902e602980b917b9038e1ea80be8193160c2c289fc817f1aac35389e50b0227a205cc055009e0d441a485d50bae176417a852b0a4612f429e80530a6a107c05c80c90b7a101c05f8be68193148c298847911921adc5ff40bd80a60d6c1a882070e96)) (q (ReplayFast.packedGroup 6 0xd6c1c143f787720e121bcc379081610346d343799b5e10246d541e5842a07041bc41df8392072c0f281df043601921ecc19d058a05fa1e8c1c114450de60ce81c703920d5c0b7821b057e0de21dbc1e90b35024e122807301250cc619c833103950ece199832b03950eb60af865c87470c3c0e440bb878e0f2c1c1838709fe02ea1cdc1e90b390de61848064825304a43354377840e071a1b6c2f302110d8e27680ac86bf0e541b2435d810200921adc4490ba10d5e0ce817e86a307940e44349887a109219ec6cb0ea10cbe36186d4864f0e441b243258a161a62182c0d3004d0c0e0e5830b038d0bde0d2817c8177126405d42f188160f02092c2e5039103fe0f787e100c20c3407f800902490aee1f4839f01050ade0e5817d038e0cac1608288854f072c14481c6852b14240a3428b865e051a144c24906160192142c4af0ca509f6228836684df05640a98267843a01da118c5990b360c54112c4eb0cf1080622082470ba107f61c7854b06f63aac3d141e78b32077622385d083b7141404141b98c36280a0d6c49b0c6906a61668554822f136c7878eaf0f1619b408b82db03b505ce2b381ba82db0fac1e3415f8bae19f20a7c003000202b2093c3ab0ab903ee0e3832d0391038e0d1829d02fd00b60168a52817700b409340b3805a3b4a041c02d0a710196016835e80a70a2c1a58288809f17442e58247005f078c0e3402d805e00b45dc85230a6202cc03285db08f2175c5f1805317ba020c2b3863b0dc61e3c5f280bb17b2188c35586a906ae0d245f0804f0a92151c526818307120ddc46d8ecd0f760a9a016c02d005e02cc2eb8be300a62f7404185670bb618ec371878f17ca02ec5ec862317c2013c2a3838907061f7c20d8ecd04222b7205dc6a90d5615640c180b30106014c0178bdd0ace175c5f180650bb62f945ca863b0cde388474380bb16961abc5b386bf02ed02ee0ea815e816701941ad835706a20d240598e8b149102ce017890f0059020e41680658bbe00ba02ec72506f501661e6804387fe0f1a017c02f17ce014c021802d0d561a9c1ad835106922df45ee8be1044a17542ee8be305ea2e5433082d710ae27643df84a90b52169c0278eab02da250c5ec822908360f445dc402f805e020c5f38053115a010c352835b06a20d2402c8b7d17ba16043308be30bb20bd45ca82d7120219bc0fe86b50d5e385c0dc405997b2020c027c05301c62f72021c02d0a56148c1ad834900860aec027822b038e1d6c26081dd0791013e15d802d009e14ac291841b07960f1c26082ed03ba0722021c04303960d440c0825f038e05f402985310a560d6c1ab864102d208140048f0903ce0a1c230874f0dea17843018bdd06ae0d441438be700b20172021c04f00a614d4298835b06a2127402185d90bba01940598231039102ce027849d005a010c2ec85dd00ca014c29a852b0a46097c176817f098203ec059406597ce014c35385310a560d5c1a8800d0012002c22e874f051a1bd45f18661005e261434087e504e22d52021c49d17ce014c35586a70a6214ac1ab83510176180c2ea8043001a00240058f0908ba0a1c3a786f500b23c8c0d6820080b31aac35486a70d3619840178985147a290441c86870b7a170415b814f092a18ac3ed871f04de099c5a140438176175410e804f11ce12745f386a90d4e14c4295835706a209f414a82850086004407d8065000e11840bf8173070a0db402c866105ee0bc450c85e903510bc635586a90d4e0bc42f48a650b06248a17bc6ab0d4e0c0c4bd405986ae0d441428ae5158e2fb454e8b531e4602040c8880480870d5c05d85d506a2013c24e802d04fa0a54142834903920bdc5f380530d561aa435285350a6214ac22e83fd07920f1c07f80430c3e0e140bd85590772000c3a781a905e21984791805885e31aac35389170b0628f2021c5350a56014c1fe85d50a6211741ab835104fa0a541428be70d561aa4353835b0c3a0e040bf85570366000c3a78be30352198418289170086217214ac5d517ce014c35586a70a6a14ac009800f1cc60ff43a78be30cc2245c51e8583141509f602985350a620d6c1a882318c820814357800502d20ee4321817e8177178402782310176003400487488177089405d4231809e002c2d742258ff62f820f3c00903cd088e1cb889683cf00340f38748840314c429584610d561a945d8874f06d2261c377898281d703ac42a41dd80a6190429a852b1e2d06c621185b8835f17c478087c6835b260c2bf898483531aa43538a0b141223344bc402d805a2c520b3c4fd06523b5209ec8430f4103ee032833c81e3216444380e9137102fe422887701e221d205ac2f3039101661b18982806b1aec37c402d814200b47418be6805b014c5ee8035005a01945e580b501f6016429a852b00a600d4016806507ee18e429180bf097a059a05fc0fb00b214d42958053006a00b403283f7017e1a1c34286ab0d52155c5e586a70d360d6c1a484ab095e18f450a8a190b5216fc2d38951140e08ac03a838100c62224507814b027a121c27a4167817e1aac1ad8349142206a42d48225129d02fe05f81dc81f700b435785350a56014c01a806507ee18e4291835b06a2059c0d681fd097a1aac35380fb120e24742bf891a835b059c01680590a6a14ac029803500ca0fdc5e58455016a) (ReplayFast.packedGroup 6 0x14941a38586803f05640a980af01ce03a4401803702aa1a8c34f801f112e163c2c8888700c200fc537401b8a4a0d1c2c3815902a602bc07380e9100608fc00f803702aa08dc05f8593110e00fc2c88547026e0bec2a1857506aa0d3c32e808900ce2b243f987e103ee135c5c480571e5e0b54053887911fa2e8200cc153015e039c07482fb0a8605240aa834f0a5a006428985150912123c24a84931122223c099888509f615fc07b871f087218e429c85fb0cf100660a980af01ce03a42a180370aea055400d82af057a0ad443d813310f2162407b803d026e151c32e853900ce1fcc3f487f7018613e4448861b0032046400f40c382b2054c05780e701d2200c0a4877508761a3400f8603003100f6299834f0a5a030c2fe85db0cf1006e0ac8153015e039c074880305f6150c01b85750a6605240aa85370dd21cf419f87311db6006c442811708ce00f408987330a8e136408884d501e20364447858f002e0dac00f83b90a7a057a089c0af01ce03a40a98871110a00dc2ba853706b2044c2e1801f0aa61742089c06302a602bc07380e90a4a055429b8347081e22342138381112213e42c380f6807b052407382fb0e7a045c38f87f50dd21aec0ac8153015e03a440180370aea14940aa834702260214288803d007e02fc0788595026e19b431c86970111045e0ac8153015e039c074880305f600dc2ba8155086a10ec078801f0b1e164c09b80bf007a045a089c6e90e661aec089808481cf02bc0a980e710fd057e11f843b0919007e0a9815510c203a4449401982a605540578525068e1a5407b853306aa18d42a1815902ae15442a7803902ce057c00c801f1029059e0a98155109a03a4438415f95462a7c3408a98826702bc09989d2826f02bc0a98155044504d60f481c48267054c0aa8554826322e43c385f0825f074c44e404d809a1972096c56d0eed04a62b4819a821f1a0430940eb87e60f22057c15302aa041c05740d78dc616d205cc56308f100de0a98155020e00dc057c347069e0d541ac8a4881130224322863f1131022605c887e809b176c1924037809a03e401b404d806e054c0aa804d01de211a026c0f5006f15ec29b8359006e173c4e8403782ae15ec419808913a602bc0aa885302b2204c0a9887f02920d3c2968037072e057c33d4037847e125415e8307006e04d4099812f067e035c76d8576806f0c1c26d843b047e125415e87330a3604c4096887d009a043c01b4089815e15ec0ab883302aa214c0ac881302a621fc075853306aa05241a7852d0b4e022415c82af056a22f44c889730a8216244e880f7087613f4094867d0c6606a41cb8603136e136c24981668253055c419815510a6054c43f81490bc617fc2fe89c7072e13542478128815f15ec0a9887f01d605541a7852d0d3e29fc0af8396811315ec19485a70476055c419815510a60564409815310fe03ac299835502920d3c2968359067e1cf439f80d71db6006c787871b136e02bc45e8019026e271c2d4867d0c6e0e5c29e854f09b6019c0ca89d102b610ec2c0808911fe00ec10240af8af60ca42d3823b02b2204c0758541015e10ec4e8432982a621fc0aa8329064603dc2c489908b4f05542bd885302a621fc1a7852d05fe0c1c4b985a7072d02be0ab883302aa214c0ac881302a621fc2998149067e1cf476d8f0f003626dc0d485a9138e135424780af0e6604bc06a401b9db6035c249801a8b53178c2fd839709b619aa11dc159102608ec11f88bd0a8227422bfc53302a60ae415a887110f217fc0d444398a660d540a987ff0fea1a3430186330bc617ec21c44fb8a6614941aa83470c2e13ec3194467857208ec00c833f08ce035c2bf45a78bfa19f208cc15302aa03a42c480f702b2200c21d82fb0a660d540a480c30c6a280c2a388970cba14f42f18c030cd61fc43f987310eea1a2408c45898a6614941a3861909f6280a2c3c6990bb61a5a21cc66b112d006e00d843901b215fe08780888af703b42bd4467803208ec23380d88af7054c0aa80f381e62122075c6390a4a0d1c34b80ea8aef013408780d48aab218c07488948a8f03a426d88968a87054c0aa8157104203a440e45418a6e0d642a885d281d7054c0aa80f70a5a0d3c31c867b0a7203ac0a9887f02aa039c429453982a60554325863f044503ae0a981550c7a03ac44045358846020a298c241040910fe0e9816087ef10fc1fb452b871e2632291c21d02f9145e108856d0b6d13ee2eb869489eb14240a1445988ae116404144f387d60f22278c567117510fe1c2843f070d13b62bd85f089d70f2421e83ca89c71e3c38344cd88821742265c2ed0391130e2b6853a843f087c10b8064897f05b428083c8875b0d041758331075912f61d0855a893f06742ad449d83b20582248c15902a6106c03c44838cc2114413885f088ff062425f89a488f3198424044679e4e1cfa22fce411cbe0d9c058816288b70b0c0bf40938886024a163c2c7057e05fa22ac311062a16720c9c3910325113e03282e105511126081844789c602b2164c3a90705080e2ac855b09460b242fa86330bba0a1a0ffc1ff069a080a21bc56b14cd046611f843b023110c6241851f08fd10be21a84d10f05108e24f84970709108628e8529084907d60fa81f100c9107e1ad8a250ba110161c1838709320ee21fdc2470402))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d417e82b10bd2095405582730e6a1cc407085a50c75160e28c858303f90e0615f83808cf7062475346719a3a37342578dc08cdb1c4406545358a6a109a334c2e70436072a333c4411515198e331803c89eb13d4081413389ba04cc23046659ac232cc2288d6a893310c423e84990705198e260865b89be0f1a27dc1970cb50be603b84fb00f50ace17c82b30e4d070e17681c28cb708540be445f8d86062422f80268cb30ccc12380648caf166c2cb831909cf139c33c449789ba125c27f8082877f0f5c1df46538a0a1092328c503021107de0c489a503ee05d2323c1cd099516a61dd85a881fb15c407e45b18ace16c202ac57100a9190e1f980ff01d515fe085851b866e08aa21ac4350972146a095c06f09520b44095810a886b146c25a8434823712ec08d432b8efe148c06582a7065624ea014c029036509be137857e898f0e540c8835c854f087413784c7054d19061d4855c8c7f0b240dc83a9034a14144e0855c8c0f06940bf42a78a46087431482a6803707a40e4859b0b320fbc00d45e78bce181a097c56d025d18f60f7859c8c6f19c42cc46079c6638841bd860702e90a26137821d0196148c0e382eb03460a2231ac65f039a1672316cd490ad63512308c6110c570e2451a4629854608840c046278aba09442e746258a4e04ca183c30701d5187630e8ddd0ada35fa30ec5710ad235f230cce9b09b116a62d4856f1a65185e0f682e30391141e28386908c1b15b42b88d0a81f31a0407c4607830629b2302c3f30b3917fe0f787e101d60fcc32c859c8bfb082c64a45fb8ad615cc6c5433b86761a622c3c56d0b0d17e60f783f30b3517d61d3855c8b0b15a42c245e78b7616da2f2c1cd0b35037632b859c802f029c00b80d301b9174e2e385cb9b2215a46c545c78ae215b470345c59a9615bc6aa45c18b7e36042b78d908b7f15c42b98de88b6315c42b68e0e8b5f36142b48d828b5b16b42b7856b1c1d16b66f685691bd516a62b585691a4506fe10881be8b4f104c20c808307de164625a83c889af3a1c26b4399873205822c7c1cd040e1f422c5c5611bdd162613581668b0f18ec710820d1329161639081238f9a043a060c3c1024608ec06044458db201b2202c44508091606163802c8aff087406f414d87ba07640a6457d88ce38022bdc5611c0d15462b08ecc89cb15cc2a884e48af307540dd45778ad619ba2aac3d50aca1f9a271c4e3137915461ea87e685070f0416382828a931bf43be45478a22059216ac56705a915162058dd48a871f9c3854541897603aa29ec56b0816394229cc4bb07910ca610a832889b3062c26c432984360ca229bc51b096e12cc21a451b879610bc1e444918836124405d42d583aa0b5228ac3a708eb11d41c245138d461a842a445118da21c2a15cc451057113f672f84f889f714340a144f983b23b8227ac31703910ee62b186b1077113c62b381bc88bb117406041a988a209c40d4419b88a209c40cd44ed89760f2a262c391098913960ea87d480870f34021837a87c30e3c3ae875106f601641f044db84d2059a26cc16103ee0fd226bc2691c7113560c082c102f90b5616a81bc898f0a740c044c594c60c9a0d9c17d03020b040d944bf87220dea24ac395032220420a6c53b1c5a22e477d87991cbe05341b243998732162a249c39104f9123e1c9879f06090bbe17781c8891b349c46b8c1688f315842b68d8888cf158c2b48dfa88cb140c03c414d829a162a182c39303220c12231c3cd07c1113e0f081c8887711a41c34439871211a41c2443582b2020c20983c6885f10640ac44218ad6268a183c3f3060e104202bcef300ad0f9e1e3850109810c1e28083070a52109a1e0c311061207221dcc6610ca10e663cc8708872f15b43374381865601920acc3e702b10dde1c8837c86d7060449d817c86cf0d041a6834b055206cc0bf43599d0e081c425816286ab14a42108404869f19641878678868f15841ea89c8867f12bc72c41db879613ac0ed432980ca0a740d0c1a102fd066e2b1819a81bb03744174325866e051a18fc5610a7502561228094857b0af463a8269190d0c2e185806083f3028404e8c6c83e707e40f98064860f140407f8443084d0b0e0e682d103910af6135827118e10aee16887e08573397c720878702c60d9c2a285ee856f321415ac0a118f108fe340860e847b0e441b3423b89ba13941e442378ae60f02111c20705b107de0e68376838b0ffc16441b987520e120d7c4650a4e118a0d4c19b03520da43a8874d1d0e1e742768164835315f42bc81ae83371c84337882b0f3a3a1c2f8858502c906561c7810082cf0b5c0b3417385ae06f20b3c1d51cfe13c20afc62f0abd04960f5812482b30fc4041414998fa027c63c413798e6114464b41338a3e130208cc5670fb9045e2b08398816f15a405b41138656113a088c561150903e62b885e481ef15944b740f58d4208f2079c151085d03c61ce82ba81d315942d840e787d612fa06fc2b70301036616180de8187075c0b940bf85da042a057c5730779022619a84f480cf126c0dc4057872a0d9a01fc2df043d00f6263851d098900de239837c803f138433c401b861e195c33c4019815e006407c8019015e03bc057801902a6055407a88468033055400c8853015e054c0794019815e039c00d801f0032054c0aa831f01ee) (ReplayFast.packedGroup 6 0x16542984345868a116a3a1ce6f13250d761ca835c8e83177c39fcd3f0e7b028466e473b881a23ba39bc29b00c91cd627583c907de020a398c41d01051cbe16580da8e5726d4036445b849e0be2165c2cb08b5035e2b080d68de7060426a81b3068a0aa22dbc6e30b6d186674386188d2f086c032433186621a5a313c6270aad157e310855e8d63026465a4677988e074c63f45798322058a251c4a30ced0f7e2b883de82af14840ab44df8ace15e2244c6f309bd035624480d4837f15b40df469987761a62287c2df06a1137e26f86b0869f13841a7433b8a1e0cea08cc1d502311c9e10a802e87f70e5c35a8532848b0fec0be40fb844e091407d822a8e4b074c096471f888210922e1cead0b851c6e65e84511b351c660508ca88e2f0624388c1d302711c0638b816085bb028c66a413b82761c0416e470d98da026c63b4709995e331c0c88c0e8dfb1bf40508705813e345a126c24d0ba11bfe04f8d288dfb329c280c09b19ad134e04f8d2c8703134c1c044b38a0212cc209808285c3103440b42a3823a0b84081429d85460a74032453589220e7c27980e702da097426e853480870e3c021447b81363352175c2eb00c90dbe1c9836e85c70d2c0f582e2827304e4711847a8cb7196c3ca46fb8c9616e237cc1d912310a5619b82948deb3414653845119f11bce28f852712511bc63968036850f05bc00782868ce732bc666826b19790f8e1f180828c0319cc22a8600873f104c1cf447587d20f8c20c80f108ea020a377c31f081a1e5a363c415078d13a61c284e90705110e28680750649025622180948d8330642b58c1c8cd7344c04d8cb48cb7217c1bf46098136027c65342f185361462016c277005905162818145098200f403a865a855f15ac17841458a06051213cc2790c11035615780cd01a90e063f7866a86130c241c046b18a0210f40414633894618ca2fcc40906f5080616c85f904021042186c10b020a0c341b1405d8a66103402e432787ba0c9a04ac07301290636311818c8d0f074c343447b841a11ea1dec40b0ad60f5c1de433f8ade0cfa2d1c6b102e9163e05085ef0b4633943778ceb0dda33742c78d090d821b1a2c7c0b50b1e2452377c0a10dde168c67286ed0d8e3372376c0a1013a003c65346c78316095631d88b91c42397c12a81768b4702842d186ed19d5168e378817f0306060410380a1013a329c0048c4d0efe003c0018d0318f233746098011010233e41ca84c70d8e1b1436486d90c761e8c2d1806c8de3028404e8ca70bde002462682530dda33ac007800319ba304c0088cf90de218ec36284c7065631e2378cd030ad615842b480df19fa340468483330d4614e42ca80b48ddb028437686ef8ada340a376c0a1013a329c0048c4d1a061bbc050809d194e00246268257025e1bb2377c09d0142329c78581d30ddb003c66e46eb8142335a374c3850712009a2f7c0a10146335a2d1c5a30a9515f6333855e84ab09540b142e987ba20aa145c105051604220b9c1d302e50b8e0e481c705d20b8c2f7457b88ce15ec2be46e7872a06443d246e5879a14e202cceab1df60dec02c836486db12ec1b640438c761d8471980428dbf380c1358d508dab351c1358dd68d873424360c5691a051afe0018c128d771b1471983930d620dea35bc0a119f917be10a8064847308e42f7424b8496023a358c06900491abe04e80a1194d1aae16080648cef14bc24d8385084d12f61a0834d04510e8e33b831907450b3673984bd059a25944c746a9918a0dca353c30f00c91296166806486b709442a9835a86170c3418542cf894a0b3c31946558caa007a352c309065a01921ccc56b03b20f6c2de83988d4713b425d82f30099138e0c884e311ad1a7e221809688ef11dc1c3469d813a3332143c34d06a60a1a342c501070d19666ae80a119cd182617681cb005a132a2d3c1d302c913d617184f4817b15a405e40d78b7a035c31d45819a5e0b5c68b4019803216022d2c0190cb1076e00c81da892f006424b438180320e0229ac0190a690c5600c8314886b006421a45378032169a194c0190651144600c853682b300640ac442f803210ba0f9c01903e5116600c8458807f006401f41138032044a0efc01903bd07d600c81f4843f006410f41e580320792078c01901e102ee00c80ba81bf006406f402d803200b2041c0190105019600c8064873f0f8c1e3425d80320fac1b983a1073e0e7407384f3010613842cb859d049a0d6a0abc14114d105560b2851111d9006658880190b49054e203881e803300440a9815504ba18247718157003114b60e981ba84bb0974597452587ae1de200cc0190a4a054c0aa852d0d091a6e2b287aa8d3315942d646959cbe0fe2347c1d313491a360c481748d17084409446898816084437646878ae606ea304cb1101422e4a299c56d133d117677084510e19097604f8b1082af182429981550a5a055c2ec825d08b91a1608184c08d07082c0ba46099622169604c8af48b071a042d94519833205fa274c50508f90c5618a8181066e019218ac17f0486060204bc24f012d0c4e1a1834112e10ac618a8678854f373c6ed84af1a3d0a962cf8bda81970a9406582a705da0aa2152cec7054909ce274846083fb0c4c05640e183160e3c28c81fd0b060dec30484330ea61d747198e5f0f0a3a6c0b1854d02ee)) (q (ReplayFast.packedGroup 6 0x366c27983ed0b0604e40c48007184d0c0627685390bbe106c6d48db5079a0ffc2628c270002315c2eb87a71b6e09c40018cbc80bf12ec29c84ed00be0ce2055c65d0f5a02ac15a87ad0cba0c042a080ab070202841558d00870305c42278106860317bc055ca2b01560c0429c85df07da366a180c00d1a3902ae351820b0c721fac29c85410bbe0f346d9856703aa137c39487231df6397c324836906ca05942c680ab09160c042f583808d4705c43f585df089e35ca32ec781067219742ef87790f4a074c050812d1a0519762ef8779096f33d462b8099197a000c6da8717184d041e0508cea80bf0bcc48a80b500ea017c083444f8a720fc425d854105e624541d6844f0455112e1b283690712112c253436d8a720db402f80b48967028466d445b8ace19ba140c18905010ce625d853905e6245405a845b0d460ce432e41db83b612dc25947fb872201620afc3b102bd157e1c4855e89670f8c25947f79a0a175468347f587fe10446e247ef87f2325a155c1d50555168e0c484bf0722168a0edc52f0a4e14d41f481db131d1fa62b0866e829b15840a6443f989610fc65a44b7883212dc1e547e58ada08344ab47ad8bbe1eb23ebc72518ad1f5604f8c128f4f15b40e987e902c91d0e04f8d028e63027c67d46eb831238f2322c191073116a6109879488830a4c3a14423813231ba0d9c6eb0f4e06ca111c38309d214142978424836717bc22087590846088c3228d21036616a468d8c7b0e6214f468c45a98446001c11187591a1a34842d485d91a5600443eb41b38a46087400381b288831914111842308821d643fa8d208883269c4c7850504de270c21242cd859a263c4d384410ca51d2e3648eab072606443a5895288471fbc21147a78bba345a211c7a71a5a108c69087590faa1f921acc27106b1108e3ac8223000e343469087d50bb2344c695801108461f5e3378e87182e32b4692819107f1108e69083a1134e0ffc2118373079a1c4a211c3a1084613a23a2c21913751bee3b9839684471fbc11143459c6612fa111cd21044634b43ac8d251a5e15bc29d8eab1a3a1bec68f838f06891bee2b7853b1a3a335c3f383d7189e00243eb4345806e335a133c5650e89093e2b7866f0d6a18ec3718211037e14f420586fa8053099c10e8523049e00a20d9c3450365088e690875904461fd66968d2f0ade1f921acc40706b11ba61c886f084471d6468686451a423474697856f0446349c1ea8d290fce1b82111cd2f0ade34b4374826f18fa34a4205812904b2088a374cd2f0ade344c3d38d2f1a5a335c31f8c170fea0a3c3fb81831a521b842c286c908d2031c37447f79a5a1f4469447f582fe060c0c082071a521dbe1cb8e311d0e0b440b1826304c119060d28640846f15bc3b782368fe70a3c2c247f19d0e15da278c6b509e1117e1c8845e8e03062c1c7840706f6038438046458c8a1fbe2ee87a68faf026465642238446313a2f3c6e30bcd19166888d2d1a1a19143ac8d2f1a4215bc0038c1703121f5a3f6c18911451fae2ef8d168fd339f473846458c8a34723efc3d70fcd19163228d2c8c97101c0d8c20d0ade38c4728864b0361191668887591a421f7c6868d251a5e062c3a78e9b0c891f7e3ac8d211a1a34bc2b787df0fcb347c31d8e3319ae273c69447df8ade335c14c8703182e0b241ff800104b2313a3edc3d70fb3114441547d78c763884322ce3d19ad12061ea81d5116612043228f0a8fab15bc2b98d148eb3177c3d340dd83de03743f0470383121c0a091c1230eb11f460be817f040e0a3c21dc1290b0a0ffc21d402f807e0b9c01747cb9de6124a1acc56902520d6433740f7881603da155c56712b5067e032819f05551f1e72f87488f87028460a4691880e0962285c50b0d211cc62578d1686a7137c73e88d6865f05b403a810286330cbc0364311888205b2146ce6b09e60c642cd420586220a341a982048b9b105439845978b36165c18cc319003d1336266816d0b991f0664a8c9b0d0232623dfc5dd1bb1160e2c18c6103a6353a2c1c1d70f3e3142230c66900c910f62de8582873b14a42978461073a0dcc21e89a887d30e8431341db873e126c04184ff03b50f8e1f483e289670f1c25983c88d6709741cf849709e504c62288130863f0c7c20686b28f7b12d41e547b78f4e1eb605187ab813e33d23d3c6eb1a2d1e960508c4c8f4336cc0518d268f3f07640ea8c548f371e6c70085711b111e6e2b185671b211c7638e8ce48f330264663479387de0f94041478f813233023c6c09f1a4d1e2e3048cac8a03026428047158132341a309c299132a1c543094787814635ca3c1ccf9013e34723c0c5ef0efb177c3bb477b814233923bccceb014235ca3bbc70519e91dd6670809f1a1d08d611a8722832f065c0cc80648ee7074c74387ca8edb33443b3c0991a111d960508d088ec7060c2914761871e0162033c067058a18cc1c24439831a10e43dc469987aa1632252c7290e461b4477d8e5f00920d9400e81608493092425241b18ad606c22d6c6990b5a162e2b1858a8ebf062c3814757813e31323aac4730a550b7e16f806481af1a0406b475181a223c23a7c56f0cdd1d3610389948e97031c013402f85be00bc03247498ae222e23a3c1d50ace23a2353c4bb021516563e086868a870f5c2a1843e865b0cb4353445b8632) (ReplayFast.packedGroup 6 0x28404286d704a9099e1338855099206fc1dd825306560b364c789a70a0a00441d08349103a10941b98e730be60e72144c2890bb6175c16642678ef6099c0df80a104de31e2133c77b10a606fc1dd83810fe2099c40446d78ade3422133c6d704cd215604e8265802232ca0dfc73d037e041c42985730142099467248538702113a428cc5909ca3182427ccc109ca33220dfc1bf109b0044357484b80223322157c00d0022312a0dfc1070f6a02844048543189904ae157840b042204ac0df4849801232d23b1c00d0b05127661f85d71885099e13387b51092155438580a1189a31e43b1849c909309bc64947b580121aba133c44f0dae099c40346d7813a037c10387b50142340c2058c4d01020ef436b806c8f6b185c39380df0436019410380090f6a332c668840b0252333c07184c8900f0284680463f8702201c6d641b9837218fa403c0070702366c1c08807104b000462b480787020f5c6da856b100d150e2b985428c83116c3a386b503061eec061461b813a33422cac56b104911de16b883e8753074c1fd432983a606f2018c26f006106e60dc86070c361902044c689189500c601880de806719bc45186b50b2900c619484f5064a110c23b40298066148c3bf8029006202241c2403383720ea416480330c0d211e2b7856b1c0d21162b585651bf520f604f8ce48a170e24285407183aa03f2030c07100c101ce14c85848067069417b8003006601ca098c2710261204600788108a1719bc74d82991c7a28e43d745078a0e142c1c342858d020a122d7c5730b5d04fe154813f021520e6238846d018e1e24010482d87ae0cfa039c07300710ba622882e885970b2c75945ed88a217b22d7c82d0b5e15b46f742dd81420b72078c385070e106407848379ab2028467143a588260e92419c0df0176081c1ff8128905f15c440f43df84220f7a319c6330ab11af610886bc817b0a6405e482d8ae216ba148c291017920a62b486fa8847027c2114825881620c2324c64919ed208631087ae8d33198434c444985da003c05f850f08910dde1bb8cb8903f0b5c40bc1d31e151a261eb8806887306040be828f030610e223dc68908f6328a344c099013e32aa32ec5710d110b061b0865c833f0b040cf4583836a160a342c3eb0cad0a361f5828c857309c415c44a38a3e128a27fc4ff0d090c761f5859c810b056c042413b863a04ea408c8171021207638f89a6902f028404e8ca28d17102c345454387ae150c4f08594902738a434344818ae61202408cce1013232c23a0c0850e81105e20b89a88fe3028c0d94649813232fa220c009013232f21afc7f107f10c061af8c0e848317646f241758316228a042c3010bae110404281750006090405a81cd122a081c23f8c3f187a09ac32448078fce14ea180c441010a05d400180b5039a2454103805f060120162b5856518890c0623f8c32848311040428175000602d40e68915040e177c02f830108fe30920bac1750882021405a81cd0bbe017c2eb8241013a332c33986498fe2059222ec56b080e1922229c09d198505d622080850bbe017c2298175000e245410385df060336d41808c2688a7110404280b5039a245410385df08a611fc61344538882021405a81cd0bbe017c22985d708ba32e46d08d9f0fe23b8222eccbd000236dc62b83d708b9197638d8db688a7177c0ba4377813233c2120c0a1013a32920bac65d19e5021602f808502ea041c35b8573048209960c482548483001c2274175810a001c02f88130bbe36b42b985db1cde114a09ccccb01cb02646814085900e201409c844f10120624053844101ca0904031805f0d6e041c2b9881113e20e44132863b1c661b1471084bf06ee009c012817702ea100406a82331e3e0212408c18900121e942a1c5730a8504e64ff8805100e017c09c88110bbe06242ed8db9032633d209cc811031204e440985730bbe36a4004854318ad205660780991825204e2ef8d729023177c6134809814233e2403c003100b177c401c6af0fff32f43fec09919e91fae65a809d1ae51f5e04e8dac8f5b1df462547a78e1e32d23c0c09919f51df604c8c4c8e53330438bc09919f11c3e04c8cea8b1f33f404c8cc48a93388472f81f688a7309c6dc86eb19e902be72680ae8883017c3d681b2852730dc2b08c348483114c120844105251326050858f19fd110602f84c9014233f42b984408a4b09ac2eb8d8c8527090402f87ad03660a4c264c5db0142341a149c293020e245405a85d7040e07340bc80a10e1e397c4b18d048917163c64842658ae619bc29d86d31d0e3bec7268264846b08d43434453856a09021b4c0a100be33f2132c1d307ae14940b2804b06d20d94264826b04ca0454245854908a51a8e224810a8cbb026465d46498bce18ea120c5df0bd6017c3d681b3190a36d42b5821304821f5c4ab857f8002309a120c1710ad6102c6b982f3122a02d47288241095215fa2f5c05f027116360c483f886bf0004625433d814636b2180c56b12ad0a06263833d06bd04e62ef8dac8157026c661405f8156017c50f40ab8e7a017e05581390602017c32e85390a820fb427683cd08360ffc000858d1b8a33e461781d505220a022c6c9f1098a113e0508c128703000c357405f81560c0402f810702710c062f7813981561df429c84bb0bbe36d402f8d730602))) (q (q (ReplayFast.packedGroup 6 0x22ac6ba809d196d0d3e698809b19a5055e30984290f4222ac3f5406180c202c667d80991985018603080b102ae0d3c2e983670bba1e641d884730a561ca21b3ccf9008633fa1a7c5d910ad055e05880610bba0d3c2e981571be6371c70287551a05055e2e986130bba055c000837b06cd0ec604c8cce86f71e641bd84731bfe319c0a68dca86f714ac3c743679a0233e4626814d19fd055e0ab8612869f04e430980b1000e055e0ab809905e9055e6808cff19d60e4c60940b18c2601842ee80b10bb2055c154c6130ba614ec7558efb0552000420883ff068a23bc6678c411b96124c70443458a4233e2154c53b1d561c843e6866f002a05040d28607051e063c6c7877318cd063e2398611006d055e006800707d6055c1d583730942049c0c185d30233046421f8858823333ac4518c4c816301842ee81190ba602c46e38e051a0611cc1a2898d00020e4461e40b18c260d1403185dd0ba600ec00080230c7602647198ccf181e0aa4660402399f2329c6758b13161e341c6808c130cde18ec0ea874707221b2c7438e3302ca063c1be837b020211ac2378403089a02c43c48022868b184c2e985dd002a0bdc0d28607011a0a3c5458141061b0264667863b1c6611cc01b855f0f5d05066758739189903662d880d91b250486319855a8233184c08c8ccb1b16174c09041198c2617740a0884b199e334465a8ca708e61fcc08c41418852184c3878121801a1d8c3378e870d6a05840c1817d040e02640af40db83221d1a06cc5b10ac6365a030c13901b60ec40a0862901b2038c186841107e603ac2ea81f30b3a0d3c32a812100c2040a186c0db0a590c1662184e31c01036e39e80d90002003406d85d3060a10441ff83451b86330467c848f185d0c1639e80d90002036c2e9863b0d8a0bd404e8db1184e0c1467a42f58e1233243a38cb481b7174c06c800102821cf400680e301b618ec719830d097212d40b384110baa17cc1ff81af0c5e0dfc1bd84690712129a0b3c2f502ce36cc65e81a90baa36da0b3c09d1992334465a81670baa19ca186c001001a03ac1e583ff05ea12fc6138c43184630ec26d8c0e85eb37146608dcd1af2136c6cd414181b20034000814105ea12a4186844a85eb00041b386f304420bd4084810b00b601d41e241418862036439e81410a2203ac254844b9b52376c6bd84771bb1050600680010e7a050407584a9061b174c0ac4141801a0004214863b1c660564254814107fe1abc39a88ef19e9056631d8e3302b2366c6138db919ea0aa61c8803682b338b432680a10619050652b8429117239040068001078a0f3402d8109020a0bd40a0834b02b2036c154817f03061abc2258d9d0e8e35c2225c44b105618c41604735985612fc6d1452d8e7a14466d48ddb1af6330c26d8dd2876313246d440d98fee03641d7c4c90ffd0c366758d071a120b5c41a42c598ae1dcc6b9415f989a14b467540d981b2057c162841d0b9a12d439a42c58f7a0f2c25c85f282bf0bdc1108607034a0ec4162855d0c5e0aa206cc1a50c0e023417b8221000e2a2c06c8075061a144425a834b0b9a057c15440d98f7a0ff41e3408d8a5e0ebc04680d900711fde39e801502ae1fdc43a816d10ae17544394875885221d222bc45706e521ce3798367044201d428847f787560f8c1f5837308ae12842f081270c06060c2e987f7087f19bc74383f9087d1fde3fb8859813233322c8c56919dd0f8e439885882af055c20e85cd07c616420abc15707c60f1a1c9c39309c521d639e866f1d0e21d443bc09d0ff921d6384843e90e714bc31783ab0c4d05166d88d9b0582065203cc079028a0f2a1a2c0c90c760d1461c47378132028465e46b98c3636ea290cc131a0a1f2c653430d861a0f22288c2f50d45126e25f8c16882f105c1d0898f0c4e126c274449981be19a426580bb042a00642218eeb09ea1cda23ac38702ae126220fc6131a8d0a2610e875a828714840a1425183b60a22122c24504a2107a14ac541074a144425183a70c4d03c627684bb0a7200340788475061a0a543794663895e14f227fc4251a950a2e20d86b909fe198a139c535073e0e844c789a707d21064251847d01060f8c2ea84b506e609cc14548358ad220d237bc3d70ded21c61c8886d80b21b8242fcefb064d1bbe23986ee8c27184c6a8465b840e1d6a309c73f10be177c6aa8cdd013e34342ee8d5308e61a043ad82070cb6184c2068d350cda31fa07dc0eb03de0fcc16c80fb01fd048e091899a90d711cc14c812311dd01ce2398072884f1d6c29884ca87730db42f7430382da039c1468311084d0b0e1a0834d04560c0a05cc3b9058602e21b6c36d0671216642c85e0846f1a04257823690d311cc32d46d787221b5a42fc85f10cf337404c8003195d0b1630382c5034a1572432c4ed00ea218e29c84bb0619217e6a8885f1a792186372836490bf214c2b6873f1a86306c66e83910bba1bc46a9431f87220c7a42ec72d097d08de16d823690b314bc1d586310c4d215e279828d096a0c44266824d069a19e418e4855841a05e2429c0110e7916a620685a8903b007c18e46a9851e3baa31ec3f30c7908ee1f584f301ce1304293852904761aa23f8c05f1aa215a46aa4793869e167239eccaf0132337236bc0590a7517ce2e68793078d109639e826784ce0e040508c130312) (ReplayFast.packedGroup 6 0xff2057c5db10c621944a240ab800e0034008886500e1025e6c88d8f08e61bc429585850722361c1478607184500f60ea84f108b500a626b845a8047008c05580af0012046409f803d00521dfc04b8522807b06cc0a1803d1b22360406c8c54821f17646c640d9867e0f5c0088d78807b177428380e5007a051416d810f0066318c06c8c66821f0394087414581ca37a40198c68828706cc19e84250f5505066b984251b0104fe0558119036600f40578d5501f235446a585dd0cda141c6a980d91a79046624880ae812f0ecc04b410f902e3172057c0ab0046107c1378003002200242e980af021e177408c813f028235ec6118d8f07221bc467541418e721d5a09fcd130e72313a08ccd1d1af2316416d8816821f043c3c3810f022628b2087cd131a2e207c62740af800600440048ddb1a5e37340518dbb0bba04fa04bc21d05f21a7c04b8143107502363f9808c8157008c05582890bba00240018119092211d42e083ff028202bc0a2810f18aa09646c0410f89221774031814d0a86313455c8abd180e318c63386e102521f4431d88310d9208240c1808d0f920f3c1e9828f1072043a0a6cc5d1052378a0a2cd9118d2150c6f440af8512170469e8c511a960f5c057853a828302ac1448119092217040118009002235e46a18c590066370208cc023015600241448119083e174c0a08d7b0e72316a0a0c28900121774001813f0282051461186e91b1d05162ee800900060a2409f81410e72301c3748c66828333ac0898c4c827f36446848c4318d238341c8847306fa1d742e987728233008c05580090022000c2ee82891b7e35e46a18cf91b9a30bc62c8dcb0ae2074c29d874b02b2370a089c5710e7103964238de90ad2378a055c32b00460044055800901ca03e40898d731b5a366c2a18c568227109435b40f989fe34fa072c4910157008c00485d3083e02ac162866e8157107c01180090ba602846758d09103e313203ec5690ada35da038c18106d60cd4038407783021354089813e80e301f403b869f02f9008e011866d0656008e01185d300e202ac6578cd1196a332c2488cc50bba333c5798af700c6329c019808d072e1f44370872106020abc14786cb1d0e060c3e68cc1021e058406387e708e211b40e7802107a60f3c3c440ab8e1e039401180710ba602ac39e40d9895e0b6c340823701f20ffc2d58207070629741ad817c8157177405587670e2a1a041cb87d1011a1c847168e8703060a3c3e687e310861d1c0b081630b0a183c0e681d1039e09b423486a1090e0e1c1c283ff06b6394438981290b6612ac25683cd086606dc107864f0e66197c15240ab892217746f48de7072e1f44743818307f20902038c07100f31cdc653407180e2008c21287fc80e31f5c2488023804602c2030c271025d008e3d380230b5e018403880d9023201e4055853a8233001c6818cf9080e09640008c4c81b3001c6f18de919fa37046f384730b0a14ac14786071bbd0186011873d0b1e0184038c5dd100501862d78061100601c429d805101573aac04c89cf199d01c62ec834480c316bc006876d10061764030807100f302646654071880e04640c1817d040e02640948cce80c3340c6838ca706b2341202ac09919f9008e0308079004617743f580610c26015401185dd00e2174c2ee85d50bde0512038c5d3047601c202ac0230bba1fac03080230ba602ac30986290e8a038c03285d30bba015406c81668157184c2ee80ab00e2175427983eb02da0a34099837307fe16ec2a987bb06cd0366075841103e6181420e86750981008e03080230c3a107c6ed8d7b1a3e37646ea868105b60e5c40c86b5095203f40ea81d31ba603ac62d402380c2008c055ca2f1a51008e03081fb004602ac06c8d871af236441c7886c81b302ac01185d30c26018406c863b0a7638cc0a0814d000203ac20884a907fe20fc16d849b1a39053645c8e411c5a38bc0a682db01fa20fc0e984a918be316423183c8829b38b471788b91a4a32b46278d1d0572074c69581bd0bb216020a0cdcd0ec237e206cce2d117238bc72f8141029a000417a809b01b105362c180fd1a4a313c693814d1a3905066e68df91c0205341c78c6900020c12055c0230ba6184c0308007047619ac006815f1c5a22e47178e5f015603f406cc48d1a4902ae3048d2e811b06040bf820703061dba011c02300c201e60558d1e8047018430980d9069e023400085d300a20aa401140519b8e340c61e86e91c09008e00085d30076018c01185d30c7607ec71988ef07fe05041478181078e014403c414188e61f2404c810f19a1023606c8745002a0694303808d02820aa62ec82a88283174c30985cf02820054303828f034a0c321a7c0d90c26174c1a784f307d605b42ec83ff02660a341b985bb0aa605f410383670e8634a21b3c5b70c750d3e006815f02b207ee3048d2c82bf1d8c3cf8d8882b322e472f8e2d1c5e18ec3e48e3302c2060c0bf817d051e081c0c7815e81b303640fd80010ba60d3c07584a902b2340c0508db4869f174c1a7861283f7184c2e9805481b31d1400680d909e6039c1f584c10bc2138426e8e6b063a0dcc0fd854f0c010d3e3f580719c5a38bc0ab8d171b7601c46d94157813a028c65640559c5a38bc3378015058a0bdc04e8207195a334402a8cb481b3184c0ab80d9069e)) (q (ReplayFast.packedGroup 6 0x3661d0853507c613a2051c045014603642128c8e81b3325406c848b190606e41b08c9b181220cc64c85150106175463c8c7305060af40d78137002d036606c8ca1191614d41cf80e30742263c1f483e30c2a13a2071c535193e003462481d90ac6001c6058c9d10de22d206ccc831936322406f80bb0a6a0e7c10383ff1926045c4198c91193203064c7861507d1028e21286b701b201142648a3f020e06e406f80bb042a086c04a80a31066030408d8009027e1454071842f025e019208dc0150106319a060c03b002a02840418d068147028c63480090c35028e08d80bb07fe037c103808100da028c36c8d2f018215ec716411b837202ec06f8095188620cc620808302ce046c00a40c181be085410d80bb0a6e185c1d384a300ca068c2ae40838176106406f821504360e9428a80e30596020c0608064825f07ac18581c88237037c10a821b01760b8c21a80650a4e0e9c25181a30c8615f2078c395032204f206cc0d9002204ea06cc4c9002209cc2f740c387d6097473585f70cad011639f8045018636a2022c5d701e20eec02280c301b2036c2a18c5701f3110467a40d98776036406e8db081b30eec31f8c27032215cc06c40f1818601146428dad1b6a33d40788d9b013e1cdc68b80090a72315c1e68003037e309a078c00701e21c12061c9f10186011407c800903f103e664a856d18fe1bec62340c3808a03e40d2873f0186175c000809d00060512061c0c3147e175c08d826b0bde14e41e681b7014206f40978c4d037f074c2528532825f04bc62c41bd825e301a0dbc29509d9046e2b6869d00121bec63240c38bae030c6e38c3d1be61b7c37386e50bdd030e2b68211036e09ac04e85ef0cde38c413a8e8705a21c2408d80c2836f08446e48df5187e0d4c6fe80a31a5614e42a083cd0502319207cc045036a06fc07c86b6834b06d40df86b681f3001c07885ee81bb00444c789a7073a194a022c0451b52011407c8d73190a06946d68db51b36102c2b580f71b6620c412c83cd01ba315a09ec551027a26f20d2c36d0eed03e602280f91ae503c60ed801101e103e669f80f90c7e36b42eb8db704a236d46d88c2703220d7c0088cbc81f30db400886091a2d01f66e7856b1ba901160228d3d09660ee407c404580fa011404e8cb480fb0ee403e41678faa305a03ec04500fa04ee04e8425198901f6022845280b715146464045808a016c0048c5480b727c4004842507723172022c1070146028467d80030bae0ee4212803b0c721d646198c8f1bca245405a82f3010209ac103821b042a073400c8de302ca023c383870b101a3a54368806d00d6011420782fb027500a603e85711b79008e01185df0046016c24880f904de050401485d702ce10942fd8db50cde1c8426180331d0e1e7462b800d01b61f9c1e680091b6e0b0465e82711dc218d42f841679bc636b46f2826b013a04bc0d240db9b8210946cd402981b6016c248826f02ce00a46c48de11b8a150c42880091a02026442740298046016c248826f0052177c0a0402982ce036c01185df00b61244014842509ca366a014cdad005219040d2ccc5001231720b3c02300b61244074c5df01f1036e02d80db084a03a42ee815f99ea004439b40e980b6105c06d80e902be340404c884a82bf008c02d8425000e00342ef8db5184e315c3228db081b7016c24880e901b6177431f8c331b5a09bc6c08de103aa00442ea8cc50e5e00340298cfd04d2034c0ff882681b712446f0826f1b02001c619841701b6377a074c02300b609bc24880f91a7a352c6a785dd01d2354a0acc5df1a81055e4228de30ac2378202dc05b00460874758832a829b2014149405b8046177c02d41438bba341a08ec7311a3d036600688a318ad02ae68080991991016e01185db00b501c60508d0480b7016c0388da91b5a36d42b58db90a763aac4e78cf480e327c4083805b0d6e17ec038853b1d5602ac29d80a11d5602746818407097e1afc65340ab9b9628746e3407180b6107c35b85fb001a001c0088071040e204c4f740779bfe38141a38dca80b7008c20f805b1b5235cc6da856d0bae36dc261866f00ee366c16287fb0afd01de008800d197a018462b405b80b635ec03b80231baa107c2eb86d5014604bc68f854118b501de20f805b1af6374c0ea8dd50ada008c0558dbf0052330c004800318b630c41ee84a5037606f424a82d5040e0b446e88d1f03021d1425d80d9053a0474084405b883e008c0a1805b0012000c03b8106818705940e98c5f0af2301a03bc5d7029a01dc0b281d318b2318c0618c0680ef1b7c135856d0e72319202dc05b004601dc2a085ee829b1c2c72f88b90ada371c3fd8c3c80ef01dc01141459996312c339812e8287107c02d802309e612ec2f74105863a093473540af813634aa02dc0230156016c0048003015e35e46c48c5518461e7c1ee83910a4a1682057c05b001202ac01185830006002408285d7015d04166e28dfb1876030e3fd84c2815f1d1c22d81831d0e1ad40be8165040e09ac0618c6480b702ac01185db00460414057805b04321bca082c0230e8a016c057c00100ef02bc0ab405b804600540ab84bb09da14e402d807700ea0412055c0ab004504fe04e8cce815700442ed80ab02ad047e2b38dfa8233367c2b68d7081b3000c25d84ed0a7201c42758075023e) (ReplayFast.packedGroup 6 0x1cec696403d871219bc74381d5007a1d1c0b282d10306098c130855d051e2082038c0170bbe01c2018c031191200c463c8099002231ca06ec09f1a3d01f662c8cf9013227da018c0f10062046403e8ddb1baa373c6bd805b04220dc40d980dd0186376206ec0dd0cb901f6018811901e2005c6ed8dd500fa373c02d87bf021f04a40878e508233005c2ee803101e204646ed8dd51af6376408dc21107f604a40e981d507fe316c2088dd2823300c407880170cd21a4c2ec8ddb1b7e37546ec8cfb1bae001c006868118620c0c62d809f1ba60e8c0408d1f0cc2206c12584ca821f196c1534071802e00ce2ec83028063005c2ee8031006603c400b80710232043a06ec7b10f661b6c72686b5025501c64d383a1131e0374282834908ae11f2019c0170bba00c407880710066043e6e68dc71b82372c3458d78806700cc6f38d8f1c1a093c70240338b82043c6f18d8b006627aa087c5c1002e046c20581250d1604a46c382070872043a092cdf91b220844003800d188631a40c88234823736041d4800d18b901c601880f1002e01c408ccdcd1b8e37046e587d10aee102c29e81831d0e04a43388161040e045e0e681c280e300c40788017022e01c46f38dff1c0a16541ed800d18cd045e00c81b3013e33f407ccd030cc6342200cc2ed0c2e1d6c0e4872704360064032829b1dd501c6072807119fa18ec67f8d011a06342420586e3087901c60728071013203e2038c0710fa222e40c18e5f013e058c0b081b304c60734082ceeb02f6070a038cde91c0216541ed800d18d100c6078803100e20e9400b89a70742177429a84e90946189a018c0f1006201c60618dcd1b8e372c03888330fa21a0431d8d7903061b8c4518747042216e43fa8c588187177400b4031848a00340618031000e160c06bc5b10cde0fec7438df3116a30f2018c0170bba141c12280c3001a035c6c88d8b03fe361c6c48d8f00621a042de892081af0914061849901be081c082809f1a0633fc6848d0701ae3402082cd291a4a34bc69380d71a5903c62ef8016811f39ac1888104802f1cfc04780170147000c3ff408f8702005a029cd730ae636b2018c79f0b06362200bc031190a005c0188053011e309c6cd840910ba15ac6da408f8146014c01887b7002e309c0478d9b0dae36b2047c01701e2023c6da85691b75023e1c88375011e12fc3a98e4110c236b2078c01706ea36646cf81190ad20c1c19c8da48147014c0188017184e366c6d9831f1b69023e1ff84ed06f1014e018815e809b30240268c8880630ad400b8053011e102401880f1014615cc29d8eab1b8e12fc61e40f180a6023c018809d01e202742b98011103e003462540f180223342047c053002e00c4050808f19fa02843b28c130ae2028436b8cf88147130c1ef8eab1b9a028c621408f813a028400680111a1220bc6254053814233ac0508017011e03c4050884d1826340c05080528063175c018405380a633e2078c56b1a05023e3db8017011e02844268c130a763aac0788de30dae371a078c0a319f1023e04780a10d85023e050836d19f901c66e685691b8d01162068797098500c615a80170062028404e804519f2340c2b586910a763aac0518c070012303a022c0a1008a33f2029c72d014500c6018809d001a00440a24031801a01c402280a119fa33ac00b84090142113c626803101023404393808f002e10241358375045a203c0088052808b011415a404d90e2326a022c04d008a005c0508cf91826340c4388d08809b01143db801700e209ac02680f10a820284680856703aa2272078c26b0a720f3427683ff0142304c07884c518b103c60e98154809b03c408b8541009a362208bc539079a13b41ff83391af2131461140f18aea03c4026810681e309ac19c8c5503b205943858d7910be308a026c53907e213b425d812505e60eb433e804c808b0ad407881b5002e1edc2278375022e0c0c3cd807104d6046c7008045001a318208dc5890ec9045e25d853909e60f341f68583022e09ac0b2870b1cbe1b444768c610ace22e208bcdfd18ca159c3fc86cd117103c600b83750f6e113c0788303100e01c4135800d0142027462681d902ca3a1c3f480f98022332a078c53907da0ce464184bb09e614e41f683cd1b1231546c6879f11da09ac2a340db87ba129206cc19111ae0d4c35d870680bb0754299805d01b21c8c00e884081b31034108872b0a65028e20684be810715c40b94029987e0e446e440178e7e005c0148da8808b05cc0e98e7e80631a6c3b886f8805327c400bc0170146011407c8db5036a00a41628396802f005c0518c84802f005c0188117014603e40518dad0ade315c16680db0fbe1b846da40178062045c0518045037235cc6138db501b2366c4198db90a2a020c2ea8cf5197a0a0c6db82c1035e09c400b40d9874a0e844c780d90a6a18543134031822e028c018863f028236c46d68c270ade03c41228db50816003406d83950fa60f341ea8db303de166a078c63f0146309c6d68c571b6a36c40c88399048a36cc2bb85951d0e0f342f288b4806335cc6d88db501be02ec2b48833040e0ffc6dc8031001a08046cd8db301e215fa018c0bb07fe037c1038c570236309c67a809f0062345a08dc081088a38b208bc0a3008a36ea071c4c701020c62051c2b50146011451f83df0ec9)))) (q (q (q (ReplayFast.packedGroup 6 0x1763098d4880b734d4011c023002d01460a88788809b31fc3098d47002e34d4026805f01d1013600b8d351aaa35440268d3f05223372026cd510bba354c05e8cdc808b102c0d8403d84ba1acc342898f099a023c1a684e6806715cc2ef8d38806310247284021851e098200cc4730a161bc200bc0c3003231fc00b801910cd005e00c86131a8e00c400c8017004200cc39e8d511a86306c6a58009081631441de83d701021dac3b48e950d9a01b44768207042207340e18d3c8067005c01080190932177c39e8d511aa6306c69e8d5519ba0024628808104220e5c21d80cf0dba01aa018c01910a5008600c8d0d1402006600c8c79004200646478017006202dc2398421192900c600c8c95003232340108c8f01e2326c2b780310dc21f7c6238009013231ca00cc0170bba00640198d06803303c40198019004200c400b80e5007a027c0d985dd1c0a01340228096809b3814176804d0fc21a44633404d86c201da01ec04d002d00ce00c803301e200f40288cea807b00640188021006603c467e80e50812342468181290d2203dc1038c4d05b23402019c019004200f475580f101ca14ea00cc01700661efc00b85dd0066341c01980210062005c00c85dd009a363c2a18c6700120ec200cc0170062008401980f1009a177407280171c0a102c04f81b3003237fc1ea87d30712088c1c2404d8bba379a019c03319f60084078803319fa01346758d090d16340a026c0170bb2005c018802101e200cc67e804d1a0200640788021006633f407c81b2809b155407b87a90f8a381c7018483018900ce0268017004203c40198ddb0ade375402d868b021e35ea026c03301e200c4026854301320234345805c809b211c0108031002e027c0d980c9009a362a064c019019237ec700840b0fa204a43a78183040e3a1c08b8160819315543d480990bb2031642380f71c0e380c665869900120764631403381e2008400b80331b9d02ce0008c5c806737a46f180e50fa219bc0c18e87013e05840b181b3039a098c08280331b01017663180091995013620582590132212462a4033842200ca010c021002e02dc0108c79004201746468c95002e00c40268c830ada11cc2ef8c9b0de216142958391051e32443038c0880bb008400b80b70042005c0188c95009a320c2b685df19360e5c3e88e870ee6060c623800918e617643f7404d992a017464685df0bba31e464c847306c2326c2b48585009a14ac14786071921017606f80bb0bba177c10383ff193204a464d405180ba340a010c051004202ca028c051004200c400b85df1a061034684856902521b5c064820718260bdc67f405180420144059c143002d01460108d03002e008402885df042203742e3801700663422028c0211a06005c01085df19d634244198cfa804300c400b802100a202cc2ef85c7008a0312059c0510bbe036405980c58bba3812059c5dd1c1a363c2b4807105da1d6c25c84b5064a1b5c08184f5029e3102028c3610c0602cc2ef85c7008a0144000873918c502ce2ef80b30c060dd41b080c51b1619a403882ed0eb612e425a8215064a040c27a806505360684775805104f207f4183857a818b1cec3a98eab1cbe1b846c88669018902ce37f873b1d56027c3708d2e804300c400b80f10042035c3df85c70bba381404f8d2d01b637fc05d853709461774108809f1a5a02ec1ff8099199e000c0048c4118ce038c0e98df701661f7206dc21103aa137c04c8ccf0006002462080db18cd035e3df85dd1b1e126426940218042171c06b8e070132332c004811318c502ce1d2829f04be02ec20c89250546040c085819f0bea02ca06bc0d701bb046c6ed40d7842200cc1fd81d301320236634800919a100ce019808c804300846ea8d8b09321bfa010c0211af6376c33485690cde3a1c04f8d1f018b01c43ad84cb0972085419281cd09ea035a010c0dd0932174c6c8853b0fa202643648183196a000c0048c2318aa020401080c5018e161206ec0dd013e344c4198d2e81b3177426940d780ca059414d80bf84c63baa038c75b017e110c1e5403388d2216c0944031806600c400b8c890bba177c6e38dcb1b9a0b842398cf88067001c019403d8e7611cc2588de2806700c41ba801700e200cc11680f1007a323c2ee8c9b192a1f0464c8c79080e0dd423984310246289c067833b111500f600b85dd01e2170401e80d71c0a04ac68140d7808a341c022805d842210340948d08807b17046c7812b19d500ce038803101e200f46048033192a326c64185d3002e324c1c98c9100ba02de2ee8c9880bb324c6418747030631e423986f10c5602da01ec03101e200f4019c01706ea00ca01ec03100e203c400b811f0bba174c06b805d1b1637ec70286f108e600f202ec40d01b208440928869188201746ff4125988601747004045842210343378751008903666c786ef1b11035e06b840d1b1630f46fd80d91be5035e2e9812501ae075461d836f1be10496611836f1b0d047e6758d011a060174609411988f2047c6c540718062046400b8019002e0dd403885df0366027c0728e49024904ae29d8eab08e61cec4e58de2824b3424681815319f9046601880170bbe003409285dd02320522092c01705da132c3ad8531078213d418b8eeb0ca2249208cc57b0a763aac08c8cd70022182208cc09f1a52) (ReplayFast.packedGroup 6 0x1952021c66f1d36010a023cc950fca1c946048001188d011600c8029008a38b44218085016e011c04b867b0bba00046198c43187a19746204047992a1f940008c08808b19bc35a8085003602dc0dd81d30cee31a462e804518c5006600c8009005200043378e870bb2011c3f28814808f332c701858d1879006600c8029008e018c3378e8700de106c164800300e205d402540718052317c6258e6904e21764632406f8052011c00c806f0e4a1a246f1406f803200a4023853b18ba01c40e6806f0fcd01c60968c6280df02146348c5d0902318403183cd0bb21674632865f0262000c625406380c601c4603806f0e4a03e2038c1890fca228c631406f980e1a2461940478052011c00080071b8e1c9462c404b8e4a37ca023c029008e371c61781890e2201f2023c029001a01da014c019005200d600d8491009900a600d80190e7a006c6a580111a8600243448c50803300a400c8da88053176400c80290cde3a6c01a85dd1bb2000467d86eb186100d63378e87008e316c0e989a50069011e3378e871bae316c1e18cc2806b000c61840298032006c6a340198052006425b800900321ffa014c01b1a7e00660388019006a00a2021cc4718ce265c6264035800600d2014c5d9005101064ca8c12805301c405c80190c76388402180010bba1b5c023853b00b20e2c36b801b00be22e472f8e2d1086310c6078a91187e00a462081a907f23b84138845104720834340829703a20102023c8551879010e02585dd008e010c71688430a763aac31d820d0e4a294441583cd078e0ffc1bf85b90bce182c635404b8c76388442a80479172397c02340358bba010c36b80868063108c386401980e202e401880350012029c2ec88b91cbe38b471780850bba37a45e38bc918ba02b46ef8de703a6228c194801901fa05940c282d3014a0aca01ac03100e202e445c8e5f198a117c61980b307860902018c071017202a42ec804b014e002431d8e211c5a38bc29d8e4d0db63aac01a820b12b6102401889cb0bf201bc514868313261a1c0e881cf09de0e341c5814b06460f4c0c38abd0e6500d601a8c46809700240254087988230e400c8c128097029c03180350bba02b406c40359172397c7168e2f0a76393436881d3114609641eb804900960efc19489a502ca0614200808701da133c17f8035022903666338c5f00323132056c8b90f0a397c0ca838f031605d4734854d0bd23192054c0710172176445c8e5f015202b401d8725008d02b6625853b1df60d840898001181e062411e81930de902a645c8e5f0a761b4406c80ad03a60f5c02580a902c9036645c845f00022052056c08518d2192c05640b98036184a04bc20b12b60574736407180e2057c6cd407180e2025c6df85dd1b9633e414c875f0032370a04bc01b1a8601c6038800d012d02b63e38046812f001c00887ad0fda2052038c01b10a5011e7018ccb0786318a016c5611879006e376800f0ffe177c00d40299c0600a4665402187661aaa00dc5d90035007600e83250eb5007628e8503015a032200dc01d02e200840f4802d038e0724173801b008e05bc121822a808f09dc08282308037143c0f481c7042e087c13b816f034e006c02781dd0d8d00b600e802103d2132c005800f005a03dc6908c4f195a34bc0838d2a805b008400e81e9099603d2010c00502360074007800b012e00840168071008e026c66885631991011e33786d3013633346258cd1181e3324639808107ba011c07780b880e3313c6568d271a560374174402d8892132c3ad8337005a3bac49284b900e1008604b800f0016046c010828b0af622e429d8e4101b2036c04d8cd1181e21c466140db81b6305a010c01d00160084710857b0c75025e007800b0236025c00e800b004238842d6863a812f025c06f80e301ba37844168e00812f22e4720809701ef026c6628c4b105a334204bc0971a4232b44a58d2a81eb004c3c1402185da1124265875b040e0cdc0bc802d004103261768108803b0074087404181ea16d200ec5d900160072014cdd50f9630f200ec005001e1db4007801d199617746678587194d007601480c90b8e046c0078361035e007470185dd1c12161c682401d82e2114407b8e2d02020f3471783c70836104c11380b7012239b4405801d180e01040dd40c9800a003c014811b021a334460780c91985043608d80290ece003c058800f0ae21b5c40a4029821e17640058029001e3334044c0991a0900a6086800f005216fc08d808908a220ac1eb877c8237004c00787288053002c007858f001e004c2df802919a2373470587db18d100a600780291986192c6654029800a004c08d8dc91bae319401486f71c05046e2df811b0e2e1f643e583d718b5046e61787db180d045e3cc8cfe82271774667410f801e1e9a086c00f0b1d042e280878a820f0f5c2b787d8820b091c35240f98922302a07bc74908a20432078c67f137e0f1a074c60d0b2233b2071cc690ac6318206fc5650b15037669785631a4d036e3fd8d1e81b337546318c3d064e37ea06bc2e705bd033e11885d103ba14a4158839a819315c436b40c5820e15b451f40c38022202205bc20d0bf9025e3c68d00807315741678038811b1d6c17682070392073423f40779172397c03b8725041a255c6034077987a1a3c631406d8ad61a42035c15b04cd)) (q (ReplayFast.packedGroup 6 0x3a46b140fb8bbe002400785d91ad6018407ac0f51ac103e62ec8d6a81eb03d46b280f70012314a07bc0531c9a0f5c21b8d6881eb014c3fd8003184103be72f80b8805b390405c4019805a006202bc02d00ad03b6016832881d700b414240e9805a1a22072c02d0201038e016823881c300b412a40df805a1f2a06ec02d0e05036e01687b881b300b412c40d7805a0632067c02d1c610316016882a818300b433740bb805a1c8205cc02d117102de0168e2c816b00b444e40b3805a06ea054c02d10b90186629805b1ad200b43378e870bc602a46b383eb002232cc030809b1dc2355c68881cd0792185c40e40a9805a19bc74384f904c902360468d64813f28ec1bb4097805a1ab2046c3d51acd018e1fb894709d100c60d687910709005e15b8063002e004c00b800500623222029c02d0a7500c60168031002e30243e5800f18e500c62f18017191a027c0298245011a025c00780bb0152166c2cc8489044a0c3c18d80308153005c0f8816902fa285c0bf408d8bc632340468053802e0674021835700a60a84033408d802e02a4646809f0bc60014122808d06aa02cc0be81690b3502ce00b83b7097a19e42cf81f102d208a40bf829f00cf019c0bf408d811a0d24282851f07ed02a60098016813f178c2ed80530bbe027a033c01702fa0ccc11481f1050d014e00b819d00860d5c51180670666014a053c5d91005027e2648c84812b00b477a4031821200c2046c4050705022e016863a80c7176464b4053845217242ac4043833a13ec0f4803d83920d5c184816e805b010c01e8063005a008c27d81e9011606640e4816f061205fa01ec08d00a600f2046c03d0ae633aa029c56f0ae602846c8803d0776177c029408b89f6029c0454063908e00f2016c03d0ade00b46b7802d19ca00b44eb403d80c6177c0468023005a00f2046c0630086023400781e9012a132c016847a811b003c046809f19a215c465a409f80c6177c04c80e8812b0bc404584fb01ad02362ef806280df003c011406380c601bc6b9856d1b6901be0628063813e018c037802d106d022e27d813506a21a5a037c043004607a427d81c70392086c0f28095061e0cb40cb80b280c7022c046802300c601ba045c0a90142022a054c02d1022336204fc02d02b6008c67280a102b6008c045cd5b005b022c04285d30152022c05a80a1013e34a40168db4816b022c04286c28153022c04285690d86028404f808b010a34bc0168dba8117006c3f880b5011615ac05440b58036352a054c01b02b21712046c043012e008a021c157023215ec03181190086008c01f806f801e1bf2021c157008615ea01fc4fb0a1e0bc4230402d811a00b2019c17904c61aa2016c02d007e01bc01e402d806601bc0118097000a00b204bc4fb03d2071c0e481e5012a0cb40cc816f04fe033a04ac1e903ce0e6a02ec597079100fe00d803f0e8601bc2b48d09013e00fe01f805d0ad228fa01fc09500ba15a46da803f08ce017201fc033004601742b4803f009a34a42ee84cb0eb607340f1820704560ecc775826302ca38143838e21132a340a04ac05d0ad2008c6b4405d812a00fc04b8033004601bc054805d1a5d02a603786b8812b01bc04a409780de15ea02ec75b05da132c30b87e100b3078c28d86a2807f017401f80590e32027401f40598006016201fc05d007e36d202ec059007e01bc2b480030d71016602c856900de310a02cc0a9007f00fc61e8097000600fc248805d199600fc0118a47012e00fc019806f0922001c703857b1b8e37542b1802f17be01646f985dd0356381405a875d0f9e340c14c818e816b3a6c04d8d290eb61d34681409780de039201fc56900de00fc04ac003188500fe2b4806f0ed900be01f802f03da087c0e5403f838e00fc0e4406f80de008c0378033012a0bc4002844f184d00b60168c3a812b13ec05c404380be010a037c09500be177c04b80950bbe017c03785610cb1017e00d805e80df00cc04a80b50bbe17fc19c806e816b00cc0f480b505de01ba04ac095000a02dc04a801b001e30342ef809d183d02de04a803309f602dc05cc0a703bd02de04a8199006600140a681e901670b1c0b740a785ca0baa04ac095014e008c6b240a78ad6008c0538d36812b021404a85df0c7e1b02053c5df010a025e52a8d5e812b184c3164033812e006c0538085012a00cc04a8097003617ac0534095812e029c04a857300360da204ac0850036017c04a8d3a80b30e3c0c583e100b23a1c74d87a31cd205841fa81770a26152c15680e105fa08bc190842d0b85029e05385ca815b001c6bc40a78ae2310c2b880030ed9025e04b8023014e0014054856d184502a63e18c28814f177c0028c230ae2310a052c0050045025e6ab857113b635ba04ac01b084a021400d841e8117022c2b5801b010a109402e408b8ade0284045801b19bd022e0428764810f01c4659407d80361d0203bc83d1a2101c604c8ce480df0b743ba406389da0bcc48a84430d4d012e1f383c8808f0e7c060404585b218f41f980eb0822138407f80fb01160252021cd690ac2359a01ecd690ad235ba014c39f007a039c22c825c803300640148db50fca1c944128c2680330064014866f1d361ad402280b7008e025c155895b13263aa433d81cd03a60a3c16885dd0bb20984021800118760fcc075860508aa) (ReplayFast.packedGroup 6 0x3047438e9b023a132c3ad81cd040e00cc0b2401f803e013402e8049014a356a024c001000e02946b28c531ac20f5c02c805b003a355c0e98d6507ae02dc06c86cf1c5e012202ccd610bb203140078664803f013400c801f1af6308c00080ad18aa36040368d8a803f013400f8c271b5236b4000800718ae366c0368db4803f007c03285df00b230f46218c311882101c4358c1280b3001c0018728803f007c618878100b1007e032801b083e006c035809b013206cc039801f187a0004631407380da340a035c059181e0024603806d18790196619805500bf000c6624059800600a2026c04d00b200646c7804f188101666b680a51881013602c804d00bb3084011800f1029013600e800100060014011805b1ab6355c629804d1965016600c80591af6013c61840598032016461180030f4d016602f80150006310c61e80731825013e0018014809b074c01e80f88097008c0ce817d0706199c24f404787f63202022cc29185608fc616403980a63bec13e402f84320884032402b9d0e1ad42d3825701d900860c480e0803f007438085d909961d6c0e68207007a11746fa4015803a006c39e804d0922008400a80b513e500562ec8047009a00bc1a5801d02e2011400a83c906c603240854015802a1d6c08540158052011c00e8171008a01342488021003e00ac017805f0036016402583c70d8e0174049804f0072005202cc2ed0215012e00e81c9039a164c01e804b01823a1c0b0818b1be9012e1a583430ab609242ab402b805e0d2c223802b0392073401e81cb0712042c0818075078e0f3404a8dc8805700bc1a1801d00be0bb40258625076a00ac02c83ef020a070417c40598c4a13042e68464803f011c026802f069600740148171008a017c27980e707d61764223801f020a023c0e6803d00b20dcc1d585f3096a02ba02cc4f3003a017c09982ed065e1d6a010c047009a007402f805909e605b407383eb082a0cc42ea828d0bba041402785c903da00842f984b50df900861f584f3075618bc1b98127092e008430f40598baa02fc01480590bba36dc0298efb04e21c6c07180b30c42060c2ae838904fa027a02cc5dd0195013605f804d0ffd012e29483e500950136026810a807306ac01c404d803a05c41618047008a132c17680590eb5011e00e801b00d61244026806b008e007400d8171011a000424882c3012d0236023806b003a01e40b88491058602e40608e871d3607dc60b84cb0eb602340f083b3045502e600e801b012f109c085406b80d602c2046c01d02e20b0c023801b09961d6c2138eeb03c20c4c115404780d627cc04680bf008e007400d804d0182007430c8648808f02fc014808d008e04e400e801b009a02e472f808b1c4207dc05b88430baa025c07780eb04263212075c01d132a1e541ff80ea81df007402f8dba81d70b246084047803a017c05f808d005203ac02385e081d7007400d804d00be03aa05fc09d005102360358029092202746d4406b811a01ac00e801b0c26017c01480bf0baa0274075cdb71b6636ec0cd8d9a81970074060809d0c3236c205fc08d016b007402f8029013a025c6da8dbb00e633d204bc09d1b71023600e801b0c26042c265875b039a081c05c80971cbe0a3c05f816480f3026c014406b805201ac03c80b50136023205ac00d01690236046800d189d023603c801d0036184c035803b016a00a404d808c816b007400d81710996109c102834106960b0c0658eea811b349c69584fd017101e62ec806b805202743ff40298052177403c4029999e007400d873d010a3344665806b198a00a466380b7007e210c607808d18e6084c2d48129038a330a046c01d0922330c0428cd100e6329a035c01d00361cf4042806b19963344667808d1986101c4358ca6811b0234660803f181e000403b408d8116388405c8e5f016a0072035cccb003a006c39e806b003a02e40458e5f1c42023466080b5800e07dc607408d811638cc20384bf00da0c0203bc0e9189501ae00e801b0e7a330c03585dd197900fe00e80b90a92022a014c01d00361cf405c8e5f0116388426c401d80ee1abc03b87ff00ee00fc005810b005219b401f850f003901de007803f804600a200ec00f003900a60148011010d00a6043802901e900f60778ee0805300f40148c53001200f40434029807a00a4046803f196600ec0848d5b01f6358c24882c3084e01da046c03d01d600fe01e8070805300f403b803d007e0db402d81071ada04046b180291ac202340848d5b0996191c3ad81e3016a08ac13183b31dd5042601e877a820300f40608e870e3a00fc02d803d01f604046594107807a177438e410587921e4c0e4403f807a07a40e4800f007e0bb423d403f902200f6011803d004600fc0344101899617640e68ee11ad503fe6298009196503f61a180fc81e3094c00c401d803a112206fcd470036358a059c695017101fe2868509070d010e0598e2f016d00f627d8043033a03c401e819d0ab20f441ec81de80f738246e58c4101be333a034c00f075d01261ff8049016601fc034820700f6320207ec341066a0c52075c00f196502366b4871d01fa3444248808d0bbe35ba046c0b70c9a3594416833f01d6314c15d808c81fb0d842ef82ed092235bc6b280f5196603a462987e11ace066c07c40f59ac235940048c5301ea))) (q (q (ReplayFast.packedGroup 5 0xc1c4838307fe0a3c61c8245187a02dc05d86bd07f6210c3ce87cd039a145c29f8599005e197c2f6402f800630fc24e86370baa176416b80448017000c00780050aea00bc1c4804b0016075c1ee803d1872044461e403d872a045a005c005005e15d41c4804b0016301c1ca8c5e805f003c017803580161eb2017c3dd012900b6003819d14460ccc026402780a61b241ae89ee803f004400a800302fe0604103816b005a007a012c003002a004400e802506ae009c0078181040e00bc1d7827b005b098416880ce804b009412d8069004a009c511802f04f600a60078802804b00940ce8028804b0094002800f02de060c03485dd0bb2205408b8395005a026466680d7199d00b637a8056804b07340b4817d040e0092013c519004e066415f802982de07340018a23040e010a013c00f05e20eba012c0430005007e0078357075d007600a806f0e51006e2ec85dd05e20674511835702420a7c2d281f504f605ba00ac011001e006c659801b00e1004602d800301e21cfa003c1b50007007c00180070022366c00f80c3000f1abc3ff8003808e001c00e801b003e350c01f8c2f00061c5c0144007808e00740088015003600940d9801d0036004439e8029000e176426581cd007a00fc61f4025808e004403c401f808e00940138035005a007c01980010082013c074877c809f0154020c05f0002000c03b401f86ea094c2ee801e806b013c016c167003a030474d85dd0eb631041038040804f009401380a3184d009e02380250f6a113c027863f006602846268d0300da33f2012c047007e0094019801d00361cf40048c51004e03a46a54027804a00cc01a801c804b007400d86130152022c1ff8391003a01640168365079a0f1c268842b031238cc3628e2106fa168c01380250d1a05dc24284f7019a08cc589805101e60f5c793805501a901661c880e4809b124411484bd0b9207c4101816e808f011c0878d3c809301fc07e8146808f1de42ee815b00460034675804718aa363c14c804d190601646bc80dd1846000c0248cb5013a007a02cc15b004600346758d8f0532001c06e8c22809b056c011800d010a33ac6c78d91017a362a024c0e909223602023cceb00121ac2006c71d0092314c00680591aca00746ab81d31ad2124402340498012021a006c5dd00b235940068d6100a6094c024400d81f201646b2800d02b6013202ccce500b2358404c826480b3016403880fe80b303dc0748032809b177c030404980661fec00f4033809a01640268d4700660064042804918b620bc6ed40598046358a026c00f016100ce0198d7a80930024058403393e236a400e817101be) (ReplayFast.packedGroup 3 0x140098010800b004400e8007005200cc00780050bba176440a839100a6039475586f5006e01ea003c011002a0074012801f000e003c01a40078016003c055800f005e001c0538ccc800f00bc0078005001600b414785e30036331c00382f10bba00c466780490e5e329c06d862301a2031c4114007800e005c01d8cbd004e060c033401b800e006a017c007001e0014005802d002e020401d802f0bc611440d7809d0072006e0ce801b00cd00e63fe85dd0e5e018c29780911002034c02b8cfe805f21dc2ec8088805b30ec607802d007230fc2ec809d184d00b66078c0907120e141c18505005e00b438f849e805f)) (q (ReplayFast.packedGroup 1 0x4621809d0182303c35a80090106301a000c0010182002c002800300561e92006c07d000d002e00380190005001e003800d0009001e011815b000b) (ReplayFast.packedGroup 0 0x14003800b004200340058003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28351 : (runProg 6 (evenMask 217) (s28351,get4 s28351 0) p28351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h75 h105 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u57 := (R u121 Z2893 121)
  have good : Claims4 f s28351 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4744,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1145,Z5787,Z1145,Z1145⟩,⟨Z1978,Z6704,Z1978,Z1978⟩,⟨(R Z2998 u114 114),(R (R Z7826 u41 41) u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z354,Z5266,Z354,Z354⟩,⟨Z1353,Z5956,Z1353,Z1353⟩,⟨(R Z2240 u75 75),(R (R Z7100 u41 41) u105 105),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3222⟩,⟨⟨Z660,Z5463,Z660,Z660⟩,⟨(R u32 Z1532 32),Z6224,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7378 u41 41) u75 75) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3465⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5631,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z6476,Z1796,Z1796⟩,⟨Z2749,(R (R Z7660 u41 41) u105 105),Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4932,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1191,Z5824,Z1191,Z1191⟩,⟨Z2025,(R (R Z6811 u41 41) u105 105),Z2025,Z2025⟩,Z3052⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5323,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1401,Z6024,Z1401,Z1401⟩,⟨(R u112 Z2280 112),(R Z7169 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z705,Z5505,Z705,Z705⟩,⟨(R u32 Z1577 32),(R Z6288 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2474 112),(R (R Z7461 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3515⟩,⟨⟨Z1023,Z5689,Z1023,Z1023⟩,⟨Z1847,Z6530,Z1847,Z1847⟩,⟨Z2789,Z7694,Z2789,Z2789⟩,Z3795⟩⟩,⟨⟨⟨Z263,Z5055,Z263,Z263⟩,⟨(R u96 Z1229 96),Z5850,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R (R Z6867 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3113⟩,⟨⟨(R Z508 u73 73),Z5372,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1444 96),Z6080,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2344 u105 105),(R (R Z7250 u41 41) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3341⟩,⟨⟨Z765,Z5530,Z765,Z765⟩,⟨(R u96 Z1643 96),Z6356,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,(R Z7518 u119 119),Z2646,Z2646⟩,Z3617⟩,⟨⟨Z1070,Z5728,Z1070,Z1070⟩,⟨(R (R Z1897 u5 5) u33 33),Z6592,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2844,(R (R Z7741 u41 41) u105 105),Z2844,Z2844⟩,Z3842⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5183,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5867,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2185 u105 105),(R (R Z7017 u41 41) u105 105),(R Z2185 u105 105),(R Z2185 u105 105)⟩,Z3163⟩,⟨⟨(R Z616 u75 75),Z5409,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1498,Z6152,Z1498,Z1498⟩,⟨(R u112 Z2377 112),(R Z7321 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5571,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z6412,Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R (R Z7590 u41 41) u105 105),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3654⟩,⟨⟨Z1124,Z5752,Z1124,Z1124⟩,⟨Z1950,(R (R (R Z6640 u41 41) u105 105) u119 119),Z1950,Z1950⟩,⟨(R u121 (R Z2942 u105 105) 121),(R (R Z7798 u41 41) u105 105),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4809,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1152,Z5799,Z1152,Z1152⟩,⟨Z1990,(R (R Z6741 u41 41) u105 105),Z1990,Z1990⟩,⟨Z3009,(R (R Z7830 u41 41) u105 105),Z3009,Z3009⟩⟩,⟨⟨Z379,Z5283,Z379,Z379⟩,⟨Z1357,Z5984,Z1357,Z1357⟩,⟨(R u48 Z2249 48),(R (R Z7130 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3228⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5477,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),(R Z6244 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7382 u41 41) u75 75) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3491⟩,⟨⟨Z992,Z5643,Z992,Z992⟩,⟨Z1818,Z6490,Z1818,Z1818⟩,⟨(R Z2756 u50 50),(R (R Z7668 u41 41) u105 105),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3761⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4962,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R Z1198 u119 119),Z5828,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R Z2029 u119 119),(R Z6835 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3075⟩,⟨⟨(R u9 Z465 9),Z5336,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R Z1409 u75 75),(R Z6040 u75 75),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2295,(R (R Z7184 u75 75) u119 119),Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z723,Z5513,Z723,Z723⟩,⟨(R u32 Z1582 32),Z6308,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),(R (R (R Z7470 u41 41) u105 105) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3524⟩,⟨⟨Z1031,Z5697,Z1031,Z1031⟩,⟨Z1854,(R (R Z6544 u41 41) u105 105),Z1854,Z1854⟩,⟨Z2796,(R (R Z7698 u41 41) u105 105),Z2796,Z2796⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5068,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5855,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z6897 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3120⟩,⟨⟨Z518,Z5377,Z518,Z518⟩,⟨(R u96 Z1452 96),Z6098,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R (R Z7273 u41 41) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3357⟩,⟨⟨Z777,Z5547,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6372,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7535 u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3632⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5738,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6603 u41 41) u105 105),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2879,(R (R Z7751 u41 41) u105 105),Z2879,Z2879⟩,Z3852⟩⟩,⟨⟨⟨Z310,Z5188,Z310,Z310⟩,⟨Z1315,Z5871,Z1315,Z1315⟩,⟨Z2189,(R (R Z7021 u41 41) u105 105),Z2189,Z2189⟩,Z3176⟩,⟨⟨Z621,Z5414,Z621,Z621⟩,⟨Z1506,Z6168,Z1506,Z1506⟩,⟨(R u112 Z2387 112),(R (R Z7328 u75 75) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3401⟩,⟨⟨(R u66 Z921 66),Z5581,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6428,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2692 49),(R (R (R Z7614 u41 41) u105 105) u119 119),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3661⟩,⟨⟨Z1128,Z5759,Z1128,Z1128⟩,⟨Z1955,Z6656,Z1955,Z1955⟩,⟨Z2962,(R (R Z7802 u41 41) u105 105),Z2962,Z2962⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4848,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1164,Z5807,Z1164,Z1164⟩,⟨Z2001,(R Z6768 u75 75),Z2001,Z2001⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z401,Z5298,Z401,Z401⟩,⟨Z1374,(R (R Z6001 u41 41) u105 105),Z1374,Z1374⟩,⟨(R u48 Z2259 48),(R (R Z7152 u41 41) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3258 u119 119)⟩,⟨⟨Z678,Z5484,Z678,Z678⟩,⟨(R u96 Z1556 96),(R (R (R Z6266 u41 41) u75 75) u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2456 48),(R (R Z7416 u41 41) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩,⟨⟨Z1005,Z5658,Z1005,Z1005⟩,⟨Z1822,Z6504,Z1822,Z1822⟩,⟨Z2775,(R (R Z7672 u41 41) u105 105),Z2775,Z2775⟩,Z3765⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5001,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1206 32),Z5832,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),(R (R Z6849 u41 41) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3092⟩,⟨⟨Z475,Z5349,Z475,Z475⟩,⟨(R u32 Z1420 32),Z6052,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2319,Z7216,Z2319,Z2319⟩,Z3322⟩,⟨⟨Z738,Z5520,Z738,Z738⟩,⟨(R u96 Z1602 96),(R (R Z6324 u41 41) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2482 112),(R Z7479 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3564⟩,⟨⟨Z1040,Z5704,Z1040,Z1040⟩,⟨Z1864,Z6560,Z1864,Z1864⟩,⟨Z2807,(R (R Z7712 u41 41) u105 105),Z2807,Z2807⟩,Z3824⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5137,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u96 Z1245 96),Z5859,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2156,(R (R Z6952 u41 41) u105 105),Z2156,Z2156⟩,(R Z3130 u57 57)⟩,⟨⟨(R u9 Z525 9),Z5388,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1466,Z6124,Z1466,Z1466⟩,⟨(R u48 Z2359 48),(R (R Z7277 u41 41) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5557,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),(R Z6388 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2672,(R (R (R Z7548 u41 41) u105 105) u119 119),Z2672,Z2672⟩,Z3641⟩,⟨⟨Z1100,Z5743,Z1100,Z1100⟩,⟨Z1927,(R Z6616 u119 119),Z1927,Z1927⟩,⟨(R Z2891 u119 119),(R (R Z7776 u41 41) u105 105),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3859⟩⟩,⟨⟨⟨Z335,Z5203,Z335,Z335⟩,⟨Z1327,Z5906,Z1327,Z1327⟩,⟨Z2208,Z7042,Z2208,Z2208⟩,Z3189⟩,⟨⟨Z628,Z5423,Z628,Z628⟩,⟨Z1511,Z6192,Z1511,Z1511⟩,⟨(R u48 Z2403 48),(R Z7343 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩,⟨⟨Z936,Z5597,Z936,Z936⟩,⟨(R u66 Z1756 66),Z6444,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u49 Z2699 49),Z7633,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3670⟩,⟨⟨Z1134,Z5767,Z1134,Z1134⟩,⟨Z1959,Z6672,Z1959,Z1959⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7818 u41 41) u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z158,Z4900,Z158,Z158⟩,⟨Z1180,Z5814,Z1180,Z1180⟩,⟨Z2014,Z6798,Z2014,Z2014⟩,Z3032⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5306,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1380,(R Z6014 u119 119),Z1380,Z1380⟩,⟨(R u112 Z2273 112),(R (R Z7156 u41 41) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3262 u119 119)⟩,⟨⟨Z697,Z5498,Z697,Z697⟩,⟨(R u96 Z1560 96),(R Z6272 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2465 48),(R Z7440 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3506⟩,⟨⟨Z1017,Z5679,Z1017,Z1017⟩,⟨Z1839,Z6516,Z1839,Z1839⟩,⟨(R (R Z2782 u114 114) u117 117),Z7689,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3773⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5040,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),Z5837,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R (R Z6863 u41 41) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3105⟩,⟨⟨(R u66 Z502 66),Z5360,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u32 Z1430 32),(R (R Z6073 u41 41) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2336,Z7238,Z2336,Z2336⟩,Z3333⟩,⟨⟨Z743,Z5525,Z743,Z743⟩,⟨(R u96 Z1607 96),Z6340,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),Z7501,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3613⟩,⟨⟨(R Z1064 u17 17),Z5720,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1870,(R (R Z6576 u41 41) u105 105),Z1870,Z1870⟩,⟨(R Z2813 u51 51),(R (R Z7716 u41 41) u105 105),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3829⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5160,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1281,Z5863,Z1281,Z1281⟩,⟨Z2179,(R (R Z6994 u41 41) u105 105),Z2179,Z2179⟩,Z3141⟩,⟨⟨Z591,Z5404,Z591,Z591⟩,⟨Z1485,Z6136,Z1485,Z1485⟩,⟨(R u48 Z2363 48),(R Z7307 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5564,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6400,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7580,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3647⟩,⟨⟨Z1114,Z5748,Z1114,Z1114⟩,⟨Z1932,(R (R Z6632 u41 41) u105 105),Z1932,Z1932⟩,⟨(R u121 (R u113 Z2928 113) 121),(R (R Z7780 u41 41) u105 105),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5242,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1336,(R Z5938 u119 119),Z1336,Z1336⟩,⟨(R Z2236 u105 105),(R (R (R Z7061 u41 41) u75 75) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3207⟩,⟨⟨(R u9 Z637 9),Z5441,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1520 32),(R (R Z6208 u41 41) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7355 u41 41) u75 75) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3455⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5618,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6460,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2742,(R (R Z7645 u41 41) u105 105),Z2742,Z2742⟩,Z3708⟩,⟨⟨Z1141,Z5779,Z1141,Z1141⟩,⟨Z1972,Z6688,Z1972,Z1972⟩,⟨(R u121 Z2982 121),(R (R Z7822 u41 41) u105 105),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4779,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1146,Z5788,Z1146,Z1146⟩,⟨Z1983,Z6710,Z1983,Z1983⟩,⟨Z2999,(R (R (R Z7827 u41 41) u105 105) u119 119),Z2999,Z2999⟩⟩,⟨⟨Z366,Z5267,Z366,Z366⟩,⟨Z1354,Z5960,Z1354,Z1354⟩,⟨(R (R Z2241 u75 75) u105 105),(R (R Z7111 u41 41) u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3223⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5464,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z6228,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),(R (R (R (R Z7379 u41 41) u75 75) u105 105) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩,⟨⟨Z989,Z5634,Z989,Z989⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6480 u119 119),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z7663 u119 119),Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4934,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1195,Z5825,Z1195,Z1195⟩,⟨(R Z2026 u119 119),(R (R Z6822 u41 41) u105 105),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3054⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5330,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1404,Z6026,Z1404,Z1404⟩,⟨(R u112 Z2285 112),(R Z7175 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z716,Z5506,Z716,Z716⟩,⟨(R u32 Z1578 32),(R Z6292 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),Z7467,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3517⟩,⟨⟨Z1024,Z5692,Z1024,Z1024⟩,⟨Z1848,Z6532,Z1848,Z1848⟩,⟨Z2790,Z7695,Z2790,Z2790⟩,Z3799⟩⟩,⟨⟨⟨Z267,Z5056,Z267,Z267⟩,⟨(R u96 Z1232 96),Z5852,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R (R Z6868 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3114⟩,⟨⟨(R u9 Z513 9),Z5373,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1445 96),Z6084,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2345,(R (R Z7258 u41 41) u105 105),Z2345,Z2345⟩,Z3351⟩,⟨⟨(R Z773 u75 75),Z5540,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1644 96),Z6360,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2647,(R (R Z7524 u41 41) u105 105),Z2647,Z2647⟩,Z3618⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5730,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1899,Z6596,Z1899,Z1899⟩,⟨Z2864,(R (R Z7748 u41 41) u105 105),Z2864,Z2864⟩,Z3847⟩⟩,⟨⟨⟨Z300,Z5184,Z300,Z300⟩,⟨Z1307,Z5868,Z1307,Z1307⟩,⟨(R Z2186 u105 105),(R (R (R Z7018 u41 41) u105 105) u119 119),(R Z2186 u105 105),(R Z2186 u105 105)⟩,Z3166⟩,⟨⟨Z617,Z5410,Z617,Z617⟩,⟨Z1500,(R Z6156 u119 119),Z1500,Z1500⟩,⟨(R u112 Z2378 112),(R Z7324 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5574,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z6416,Z1723,Z1723⟩,⟨(R u49 Z2686 49),(R (R Z7598 u41 41) u105 105),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3656⟩,⟨⟨Z1125,Z5753,Z1125,Z1125⟩,⟨Z1951,(R (R Z6644 u41 41) u105 105),Z1951,Z1951⟩,⟨Z2946,(R (R (R Z7799 u41 41) u105 105) u119 119),Z2946,Z2946⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4819,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1160,Z5800,Z1160,Z1160⟩,⟨Z1993,(R Z6744 u119 119),Z1993,Z1993⟩,⟨Z3018,(R (R Z7831 u41 41) u105 105),Z3018,Z3018⟩⟩,⟨⟨Z380,Z5286,Z380,Z380⟩,⟨Z1358,Z5992,Z1358,Z1358⟩,⟨(R u48 Z2253 48),(R Z7133 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3232⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5478,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R Z6248 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),(R (R Z7394 u75 75) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3495⟩,⟨⟨Z993,Z5648,Z993,Z993⟩,⟨Z1819,Z6492,Z1819,Z1819⟩,⟨(R Z2757 u50 50),(R (R (R Z7669 u41 41) u105 105) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3762⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4965,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R Z1199 u119 119),Z5829,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2032 48),Z6837,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3077⟩,⟨⟨(R u9 Z469 9),Z5337,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R Z1411 u75 75),Z6044,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2303,Z7189,Z2303,Z2303⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z724,Z5514,Z724,Z724⟩,⟨(R u96 Z1599 96),Z6312,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2479 112),(R (R Z7471 u41 41) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3525⟩,⟨⟨Z1035,Z5698,Z1035,Z1035⟩,⟨Z1858,Z6548,Z1858,Z1858⟩,⟨Z2797,(R Z7701 u119 119),Z2797,Z2797⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5072,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5856,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R (R Z6910 u41 41) u105 105),Z2136,Z2136⟩,Z3121⟩,⟨⟨Z519,Z5378,Z519,Z519⟩,⟨(R u96 Z1456 96),Z6100,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7274 u41 41) u105 105) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5548,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),(R (R Z6376 u41 41) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7539 u41 41) u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3635⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5740,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6604 u41 41) u105 105),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2887 u119 119),(R (R Z7752 u41 41) u105 105),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5189,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1316,Z5872,Z1316,Z1316⟩,⟨Z2197,Z7025,Z2197,Z2197⟩,Z3181⟩,⟨⟨Z622,Z5415,Z622,Z622⟩,⟨Z1507,Z6180,Z1507,Z1507⟩,⟨(R u112 Z2388 112),(R (R (R Z7336 u41 41) u75 75) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3433⟩,⟨⟨(R u66 Z923 66),Z5584,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1749,Z6432,Z1749,Z1749⟩,⟨(R u49 Z2693 49),(R (R Z7615 u41 41) u105 105),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3663⟩,⟨⟨Z1129,Z5760,Z1129,Z1129⟩,⟨Z1956,(R Z6660 u119 119),Z1956,Z1956⟩,⟨Z2965,(R Z7808 u119 119),Z2965,Z2965⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4854,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1167,Z5809,Z1167,Z1167⟩,⟨Z2004,(R (R (R Z6772 u41 41) u75 75) u105 105),Z2004,Z2004⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z403,Z5303,Z403,Z403⟩,⟨Z1375,(R (R Z6004 u41 41) u105 105),Z1375,Z1375⟩,⟨(R u48 Z2260 48),(R (R Z7153 u41 41) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3259 u119 119)⟩,⟨⟨Z680,Z5486,Z680,Z680⟩,⟨(R u96 Z1557 96),(R (R (R Z6267 u41 41) u75 75) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2457 48),(R (R Z7427 u41 41) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩,⟨⟨Z1014,Z5668,Z1014,Z1014⟩,⟨Z1828,(R (R Z6506 u41 41) u105 105),Z1828,Z1828⟩,⟨Z2776,(R Z7678 u119 119),Z2776,Z2776⟩,Z3767⟩⟩,⟨⟨⟨Z185,Z5007,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5833,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R (R Z6856 u41 41) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3101⟩,⟨⟨Z497,Z5353,Z497,Z497⟩,⟨(R u32 Z1424 32),Z6056,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,(R (R Z7220 u41 41) u105 105),Z2329,Z2329⟩,Z3326⟩,⟨⟨Z739,Z5521,Z739,Z739⟩,⟨(R u96 Z1603 96),Z6328,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),(R Z7485 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3566⟩,⟨⟨Z1041,Z5706,Z1041,Z1041⟩,⟨Z1865,Z6564,Z1865,Z1865⟩,⟨(R Z2808 u51 51),(R (R Z7713 u41 41) u105 105),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3825⟩⟩,⟨⟨⟨Z287,Z5143,Z287,Z287⟩,⟨Z1254,Z5860,Z1254,Z1254⟩,⟨(R Z2159 u41 41),(R (R Z6964 u41 41) u105 105),(R Z2159 u41 41),(R Z2159 u41 41)⟩,(R Z3131 u57 57)⟩,⟨⟨Z567,Z5389,Z567,Z567⟩,⟨Z1481,Z6128,Z1481,Z1481⟩,⟨(R u48 Z2360 48),(R Z7283 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3380⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5560,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6392,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2673,(R (R Z7550 u41 41) u105 105),Z2673,Z2673⟩,Z3642⟩,⟨⟨Z1101,Z5744,Z1101,Z1101⟩,⟨Z1929,Z6620,Z1929,Z1929⟩,⟨Z2892,(R (R Z7777 u41 41) u105 105),Z2892,Z2892⟩,Z3860⟩⟩,⟨⟨⟨Z336,Z5204,Z336,Z336⟩,⟨Z1330,Z5914,Z1330,Z1330⟩,⟨Z2209,(R (R Z7046 u41 41) u105 105),Z2209,Z2209⟩,Z3202⟩,⟨⟨(R u9 Z630 9),Z5427,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1512,(R (R Z6205 u41 41) u105 105),Z1512,Z1512⟩,⟨(R u48 Z2404 48),(R Z7345 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3451⟩,⟨⟨Z941,Z5603,Z941,Z941⟩,⟨(R (R Z1759 u97 97) u114 114),Z6448,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u49 Z2700 49),(R (R Z7636 u41 41) u105 105),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3672⟩,⟨⟨Z1137,Z5775,Z1137,Z1137⟩,⟨Z1960,(R Z6676 u119 119),Z1960,Z1960⟩,⟨(R u121 Z2975 121),(R (R (R Z7819 u41 41) u105 105) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨Z159,Z4903,Z159,Z159⟩,⟨Z1185,Z5815,Z1185,Z1185⟩,⟨Z2016,(R (R Z6799 u41 41) u105 105),Z2016,Z2016⟩,Z3035⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5308,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1388,(R Z6016 u119 119),Z1388,Z1388⟩,⟨(R u112 Z2274 112),(R (R Z7157 u41 41) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3264⟩,⟨⟨Z702,Z5499,Z702,Z702⟩,⟨(R u96 Z1561 96),(R Z6276 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),Z7443,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3510⟩,⟨⟨Z1018,Z5681,Z1018,Z1018⟩,⟨Z1844,(R Z6520 u119 119),Z1844,Z1844⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7690 u41 41) u105 105),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3774⟩⟩,⟨⟨⟨Z247,Z5046,Z247,Z247⟩,⟨(R u32 Z1218 32),Z5842,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R (R Z6864 u41 41) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3107⟩,⟨⟨(R u66 Z503 66),Z5362,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u32 Z1431 32),(R (R Z6074 u41 41) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2341,Z7240,Z2341,Z2341⟩,Z3335⟩,⟨⟨Z747,Z5526,Z747,Z747⟩,⟨(R u96 Z1608 96),Z6344,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7504,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3614⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5723,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨Z2840,(R (R Z7717 u41 41) u105 105),Z2840,Z2840⟩,Z3830⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5164,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u121 Z1284 121),Z5864,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z2182,(R (R Z7002 u41 41) u105 105),Z2182,Z2182⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z612 u75 75),Z5405,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1486,Z6140,Z1486,Z1486⟩,⟨(R u48 Z2364 48),(R Z7311 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3388⟩,⟨⟨Z883,Z5565,Z883,Z883⟩,⟨(R u96 Z1656 96),Z6402,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7581 u41 41) u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3649⟩,⟨⟨Z1119,Z5749,Z1119,Z1119⟩,⟨Z1934,(R (R Z6633 u41 41) u105 105),Z1934,Z1934⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R Z7781 u41 41) u105 105),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5253,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1338,Z5942,Z1338,Z1338⟩,⟨(R (R Z2237 u75 75) u105 105),Z7071,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3208⟩,⟨⟨Z647,Z5450,Z647,Z647⟩,⟨(R u32 Z1522 32),Z6212,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7363 u41 41) u75 75) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3456⟩,⟨⟨Z967,Z5623,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6464,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2743,(R (R Z7653 u41 41) u105 105),Z2743,Z2743⟩,Z3710⟩,⟨⟨Z1142,Z5780,Z1142,Z1142⟩,⟨Z1974,(R Z6692 u119 119),Z1974,Z1974⟩,⟨Z2984,(R (R (R Z7823 u41 41) u105 105) u119 119),Z2984,Z2984⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4786,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1147,Z5792,Z1147,Z1147⟩,⟨Z1988,Z6712,Z1988,Z1988⟩,⟨Z3005,(R (R (R Z7828 u41 41) u105 105) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z377,Z5272,Z377,Z377⟩,⟨Z1355,Z5964,Z1355,Z1355⟩,⟨(R u48 Z2243 48),(R (R Z7121 u41 41) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3225⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5473,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z6232,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z7380 u41 41) u75 75) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨Z990,Z5636,Z990,Z990⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6484,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2754,Z7666,Z2754,Z2754⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4948,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1196 u119 119),Z5826,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R Z2027 u119 119),Z6831,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3066⟩,⟨⟨(R (R u9 Z429 9) u41 41),Z5331,(R (R u9 Z429 9) u41 41),(R (R u9 Z429 9) u41 41)⟩,⟨(R Z1407 u75 75),Z6028,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2287 112),(R Z7180 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z720,Z5507,Z720,Z720⟩,⟨(R u32 Z1579 32),Z6296,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2476 112),(R (R Z7468 u41 41) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3519⟩,⟨⟨Z1025,Z5694,Z1025,Z1025⟩,⟨Z1850,Z6536,Z1850,Z1850⟩,⟨Z2791,Z7696,Z2791,Z2791⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5058,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z5853,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R Z6874 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3115⟩,⟨⟨(R u9 Z515 9),Z5374,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u96 Z1446 96),(R Z6088 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2346 u105 105),(R (R Z7265 u41 41) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3352⟩,⟨⟨Z774,Z5541,Z774,Z774⟩,⟨(R u96 Z1645 96),Z6364,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2648,Z7531,Z2648,Z2648⟩,Z3619⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5731,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6600,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2865,(R (R Z7749 u41 41) u105 105),Z2865,Z2865⟩,Z3848⟩⟩,⟨⟨⟨Z308,Z5185,Z308,Z308⟩,⟨Z1312,Z5869,Z1312,Z1312⟩,⟨(R Z2187 u105 105),(R (R Z7019 u41 41) u105 105),(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3167⟩,⟨⟨Z618,Z5411,Z618,Z618⟩,⟨Z1501,Z6160,Z1501,Z1501⟩,⟨(R u112 Z2385 112),(R (R (R Z7325 u41 41) u75 75) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5576,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6420,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2687 49),(R (R Z7605 u41 41) u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3658⟩,⟨⟨Z1126,Z5757,Z1126,Z1126⟩,⟨Z1953,(R (R Z6648 u41 41) u105 105),Z1953,Z1953⟩,⟨Z2958,(R (R Z7800 u41 41) u105 105),Z2958,Z2958⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4827,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1161,Z5801,Z1161,Z1161⟩,⟨Z1996,Z6751,Z1996,Z1996⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7832 u41 41) u105 105),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z386,Z5287,Z386,Z386⟩,⟨Z1359,Z5996,Z1359,Z1359⟩,⟨(R u48 Z2254 48),(R (R Z7138 u41 41) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3234⟩,⟨⟨Z671,Z5479,Z671,Z671⟩,⟨(R u96 Z1548 96),(R Z6260 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),(R (R Z7404 u41 41) u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3496⟩,⟨⟨Z999,Z5649,Z999,Z999⟩,⟨Z1820,Z6496,Z1820,Z1820⟩,⟨(R Z2759 u50 50),(R (R Z7670 u41 41) u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3763⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4969,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R Z1200 u119 119),Z5830,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u48 Z2038 48),Z6838,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3078⟩,⟨⟨Z471,Z5338,Z471,Z471⟩,⟨(R u32 Z1414 32),Z6046,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2309,(R (R Z7195 u41 41) u105 105),Z2309,Z2309⟩,Z3318⟩,⟨⟨Z736,Z5518,Z736,Z736⟩,⟨(R u96 Z1600 96),Z6320,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2480 112),(R (R Z7472 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3528⟩,⟨⟨Z1036,Z5701,Z1036,Z1036⟩,⟨Z1860,Z6552,Z1860,Z1860⟩,⟨Z2801,(R (R Z7705 u41 41) u105 105),Z2801,Z2801⟩,Z3821⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5083,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u96 Z1242 96),Z5857,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2154,(R (R (R Z6925 u41 41) u75 75) u105 105),Z2154,Z2154⟩,Z3125⟩,⟨⟨Z522,Z5381,Z522,Z522⟩,⟨(R u96 Z1457 96),Z6104,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),(R (R Z7275 u41 41) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5550,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z6380,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7546 u41 41) u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3637⟩,⟨⟨Z1095,Z5741,Z1095,Z1095⟩,⟨Z1924,Z6608,Z1924,Z1924⟩,⟨(R Z2888 u119 119),(R (R Z7753 u41 41) u105 105),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3855⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5191,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1321,Z5874,Z1321,Z1321⟩,⟨Z2199,(R Z7037 u75 75),Z2199,Z2199⟩,Z3182⟩,⟨⟨(R u9 Z624 9),Z5416,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1509,Z6182,Z1509,Z1509⟩,⟨(R u112 Z2389 112),(R (R Z7339 u75 75) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3434⟩,⟨⟨(R u66 Z926 66),Z5585,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u66 Z1751 66),(R Z6436 u119 119),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u49 Z2694 49),(R (R Z7616 u41 41) u105 105),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3665⟩,⟨⟨Z1130,Z5764,Z1130,Z1130⟩,⟨Z1957,Z6664,Z1957,Z1957⟩,⟨(R (R Z2967 u50 50) u57 57),Z7811,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4863,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1175,Z5812,Z1175,Z1175⟩,⟨Z2007,(R (R Z6775 u75 75) u119 119),Z2007,Z2007⟩,(R u121 Z3028 121)⟩,⟨⟨Z404,Z5304,Z404,Z404⟩,⟨Z1376,Z6008,Z1376,Z1376⟩,⟨(R u48 Z2261 48),(R (R (R Z7154 u41 41) u105 105) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3260⟩,⟨⟨Z694,Z5487,Z694,Z694⟩,⟨(R u96 Z1558 96),(R (R (R Z6268 u41 41) u75 75) u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),Z7433,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3503⟩,⟨⟨Z1015,Z5669,Z1015,Z1015⟩,⟨Z1834,(R (R Z6508 u41 41) u105 105),Z1834,Z1834⟩,⟨Z2780,Z7681,Z2780,Z2780⟩,Z3769⟩⟩,⟨⟨⟨Z186,Z5028,Z186,Z186⟩,⟨(R u32 Z1210 32),Z5834,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z6858,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3103⟩,⟨⟨Z498,Z5357,Z498,Z498⟩,⟨(R u32 Z1425 32),Z6060,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2330,(R (R Z7231 u41 41) u105 105),Z2330,Z2330⟩,Z3328⟩,⟨⟨Z740,Z5522,Z740,Z740⟩,⟨(R u96 Z1604 96),Z6332,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),(R (R Z7494 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3568⟩,⟨⟨Z1042,Z5707,Z1042,Z1042⟩,⟨Z1866,Z6568,Z1866,Z1866⟩,⟨(R Z2809 u51 51),(R (R (R Z7714 u41 41) u105 105) u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3827⟩⟩,⟨⟨⟨Z288,Z5146,Z288,Z288⟩,⟨(R u9 Z1257 9),Z5861,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2162,(R (R Z6975 u41 41) u105 105),Z2162,Z2162⟩,(R u121 Z3137 121)⟩,⟨⟨Z588,Z5393,Z588,Z588⟩,⟨Z1483,Z6130,Z1483,Z1483⟩,⟨(R u48 Z2361 48),(R Z7294 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3382⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5562,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6396,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2674,(R (R Z7551 u41 41) u105 105),Z2674,Z2674⟩,Z3644⟩,⟨⟨Z1102,Z5745,Z1102,Z1102⟩,⟨Z1930,Z6624,Z1930,Z1930⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R (R Z7778 u41 41) u105 105) u119 119),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z3861⟩⟩,⟨⟨⟨Z346,Z5211,Z346,Z346⟩,⟨Z1333,Z5922,Z1333,Z1333⟩,⟨Z2223,Z7050,Z2223,Z2223⟩,Z3204⟩,⟨⟨(R u9 Z631 9),Z5430,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1514,(R (R Z6206 u41 41) u105 105),Z1514,Z1514⟩,⟨(R u48 Z2405 48),(R (R (R Z7346 u41 41) u75 75) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3452⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5608,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z6452,Z1765,Z1765⟩,⟨Z2734,(R Z7639 u119 119),Z2734,Z2734⟩,Z3677⟩,⟨⟨Z1139,Z5776,Z1139,Z1139⟩,⟨Z1969,Z6680,Z1969,Z1969⟩,⟨(R u121 Z2976 121),(R (R Z7820 u41 41) u105 105),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z160,Z4916,Z160,Z160⟩,⟨Z1186,Z5816,Z1186,Z1186⟩,⟨Z2018,(R Z6802 u119 119),Z2018,Z2018⟩,(R u121 Z3041 121)⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5309,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1395,Z6020,Z1395,Z1395⟩,⟨(R u112 Z2275 112),(R Z7159 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z703,Z5501,Z703,Z703⟩,⟨(R u32 Z1575 32),(R (R Z6280 u75 75) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),(R (R Z7446 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3512⟩,⟨⟨Z1019,Z5683,Z1019,Z1019⟩,⟨Z1845,Z6524,Z1845,Z1845⟩,⟨(R (R Z2785 u114 114) u117 117),Z7692,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3793⟩⟩,⟨⟨⟨Z261,Z5047,Z261,Z261⟩,⟨(R u32 Z1219 32),Z5848,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R (R (R Z6865 u41 41) u105 105) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3108⟩,⟨⟨Z504,Z5368,Z504,Z504⟩,⟨(R u32 Z1432 32),(R (R Z6075 u41 41) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2342 u105 105),(R (R Z7241 u41 41) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3337⟩,⟨⟨Z748,Z5528,Z748,Z748⟩,⟨(R u32 Z1636 32),Z6348,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2628,(R (R Z7505 u41 41) u105 105),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5726,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6584,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2841,(R Z7729 u119 119),Z2841,Z2841⟩,Z3831⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5176,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u121 Z1287 121),Z5865,(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨(R Z2183 u105 105),(R (R Z7009 u41 41) u105 105),(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z613 u75 75),Z5407,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1490,(R (R Z6144 u41 41) u105 105),Z1490,Z1490⟩,⟨(R u112 Z2375 112),(R (R (R Z7313 u41 41) u75 75) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3390⟩,⟨⟨Z894,Z5569,Z894,Z894⟩,⟨(R u96 Z1657 96),Z6404,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7583,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3651⟩,⟨⟨Z1121,Z5750,Z1121,Z1121⟩,⟨Z1943,(R (R Z6636 u41 41) u105 105),Z1943,Z1943⟩,⟨(R u121 (R u113 Z2934 113) 121),(R Z7793 u119 119),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5257,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1343,Z5950,Z1343,Z1343⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7075 u41 41) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3210⟩,⟨⟨Z648,Z5453,Z648,Z648⟩,⟨(R u32 Z1530 32),Z6216,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7370 u41 41) u75 75) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3458⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5624,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6468 u41 41) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2744,(R Z7656 u119 119),Z2744,Z2744⟩,Z3715⟩,⟨⟨Z1143,Z5784,Z1143,Z1143⟩,⟨Z1976,(R Z6696 u119 119),Z1976,Z1976⟩,⟨Z2985,(R (R Z7824 u41 41) u105 105),Z2985,Z2985⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4795,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1148,Z5794,Z1148,Z1148⟩,⟨Z1989,(R (R Z6724 u41 41) u105 105),Z1989,Z1989⟩,⟨Z3006,(R (R (R Z7829 u41 41) u105 105) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z378,Z5280,Z378,Z378⟩,⟨Z1356,Z5980,Z1356,Z1356⟩,⟨(R u48 Z2248 48),Z7125,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3226⟩,⟨⟨(R Z667 u73 73),Z5476,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1535 32),(R Z6240 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7381 u41 41) u75 75) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩,⟨⟨Z991,Z5637,Z991,Z991⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6488,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z2755 u50 50),(R (R Z7667 u41 41) u105 105),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4953,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1197 u119 119),Z5827,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R Z2028 u119 119),(R (R Z6832 u41 41) u105 105),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3067⟩,⟨⟨Z459,Z5335,Z459,Z459⟩,⟨Z1408,Z6036,Z1408,Z1408⟩,⟨Z2292,(R (R (R Z7181 u41 41) u75 75) u105 105),Z2292,Z2292⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z721,Z5508,Z721,Z721⟩,⟨(R u32 Z1581 32),Z6304,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2477 112),(R (R Z7469 u41 41) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3521⟩,⟨⟨Z1030,Z5695,Z1030,Z1030⟩,⟨Z1852,Z6540,Z1852,Z1852⟩,⟨Z2795,Z7697,Z2795,Z2795⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5062,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5854,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R (R Z6894 u41 41) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3119⟩,⟨⟨(R u9 Z516 9),Z5376,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1450 96),Z6092,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2347 u105 105),(R (R Z7272 u41 41) u105 105),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3353⟩,⟨⟨(R Z775 u75 75),Z5543,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1646 96),Z6368,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7532 u41 41) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3620⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5733,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6601 u41 41) u105 105),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2866,(R (R (R Z7750 u41 41) u105 105) u119 119),Z2866,Z2866⟩,Z3849⟩⟩,⟨⟨⟨Z309,Z5186,Z309,Z309⟩,⟨Z1314,Z5870,Z1314,Z1314⟩,⟨Z2188,(R (R Z7020 u41 41) u105 105),Z2188,Z2188⟩,Z3175⟩,⟨⟨(R u9 Z619 9),Z5413,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1503,Z6164,Z1503,Z1503⟩,⟨(R u112 Z2386 112),(R Z7327 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩,⟨⟨Z920,Z5580,Z920,Z920⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6424 u41 41) u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2688 49),(R (R Z7613 u41 41) u105 105),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3660⟩,⟨⟨Z1127,Z5758,Z1127,Z1127⟩,⟨Z1954,(R (R Z6652 u41 41) u105 105),Z1954,Z1954⟩,⟨Z2959,(R (R Z7801 u41 41) u105 105),Z2959,Z2959⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4830,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1163,Z5805,Z1163,Z1163⟩,⟨Z1997,(R (R Z6757 u41 41) u105 105),Z1997,Z1997⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7845 u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z400,Z5293,Z400,Z400⟩,⟨Z1360,Z6000,Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R (R Z7145 u41 41) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3235⟩,⟨⟨Z676,Z5480,Z676,Z676⟩,⟨(R u96 Z1549 96),(R (R (R Z6265 u41 41) u75 75) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),Z7412,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3498⟩,⟨⟨Z1001,Z5652,Z1001,Z1001⟩,⟨Z1821,Z6500,Z1821,Z1821⟩,⟨Z2774,(R (R Z7671 u41 41) u105 105),Z2774,Z2774⟩,Z3764⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4984,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1203 32),Z5831,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R (R Z6841 u41 41) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3086⟩,⟨⟨Z472,Z5339,Z472,Z472⟩,⟨(R u32 Z1419 32),Z6048,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2315,(R (R Z7208 u41 41) u105 105),Z2315,Z2315⟩,Z3320⟩,⟨⟨Z737,Z5519,Z737,Z737⟩,⟨(R u96 Z1601 96),(R (R Z6322 u41 41) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),(R (R Z7473 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3533⟩,⟨⟨Z1037,Z5702,Z1037,Z1037⟩,⟨Z1863,(R Z6556 u119 119),Z1863,Z1863⟩,⟨Z2802,(R Z7708 u119 119),Z2802,Z2802⟩,Z3823⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5098,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u96 Z1244 96),Z5858,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2155,(R (R Z6939 u41 41) u105 105),Z2155,Z2155⟩,(R Z3127 u57 57)⟩,⟨⟨(R u9 Z524 9),Z5386,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1458 96),Z6120,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R (R Z7276 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3375⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5554,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z6384,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2671,(R (R Z7547 u41 41) u105 105),Z2671,Z2671⟩,Z3639⟩,⟨⟨Z1096,Z5742,Z1096,Z1096⟩,⟨Z1925,Z6612,Z1925,Z1925⟩,⟨(R Z2890 u119 119),(R (R Z7769 u41 41) u105 105),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5192,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1325,Z5879,Z1325,Z1325⟩,⟨Z2206,Z7038,Z2206,Z2206⟩,Z3184⟩,⟨⟨(R u9 Z625 9),Z5417,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1510,Z6184,Z1510,Z1510⟩,⟨(R u48 Z2402 48),(R Z7342 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5586,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u66 Z1753 66),Z6440,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u49 Z2698 49),(R (R Z7617 u41 41) u105 105),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3668⟩,⟨⟨Z1131,Z5765,Z1131,Z1131⟩,⟨Z1958,Z6668,Z1958,Z1958⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7814 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨Z141,Z4875,Z141,Z141⟩,⟨Z1177,Z5813,Z1177,Z1177⟩,⟨Z2010,(R (R Z6786 u41 41) u105 105),Z2010,Z2010⟩,Z3031⟩,⟨⟨Z405,Z5305,Z405,Z405⟩,⟨Z1378,Z6012,Z1378,Z1378⟩,⟨(R u112 Z2269 112),(R (R Z7155 u41 41) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3261 u119 119)⟩,⟨⟨Z695,Z5492,Z695,Z695⟩,⟨(R u96 Z1559 96),(R Z6270 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),(R (R Z7437 u41 41) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3505⟩,⟨⟨Z1016,Z5671,Z1016,Z1016⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7684 u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3771⟩⟩,⟨⟨⟨Z187,Z5035,Z187,Z187⟩,⟨(R u32 Z1215 32),Z5836,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R Z6859 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3104⟩,⟨⟨Z501,Z5359,Z501,Z501⟩,⟨(R u32 Z1426 32),Z6068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2335,(R Z7234 u119 119),Z2335,Z2335⟩,Z3331⟩,⟨⟨Z742,Z5524,Z742,Z742⟩,⟨(R u96 Z1606 96),(R Z6336 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z7497 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3595⟩,⟨⟨Z1044,Z5712,Z1044,Z1044⟩,⟨Z1869,Z6572,Z1869,Z1869⟩,⟨(R Z2810 u51 51),(R (R Z7715 u41 41) u105 105),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3828⟩⟩,⟨⟨⟨Z289,Z5147,Z289,Z289⟩,⟨(R u9 Z1260 9),Z5862,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2176,(R (R Z6985 u41 41) u105 105),Z2176,Z2176⟩,(R u121 Z3138 121)⟩,⟨⟨Z590,Z5394,Z590,Z590⟩,⟨Z1484,Z6132,Z1484,Z1484⟩,⟨(R u48 Z2362 48),(R (R (R Z7300 u41 41) u75 75) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5563,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z6398,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7571 u41 41) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3645⟩,⟨⟨Z1105,Z5746,Z1105,Z1105⟩,⟨Z1931,Z6628,Z1931,Z1931⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R Z7779 u41 41) u105 105),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5217,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1335,Z5930,Z1335,Z1335⟩,⟨Z2232,(R Z7053 u75 75),Z2232,Z2232⟩,Z3206⟩,⟨⟨Z634,Z5436,Z634,Z634⟩,⟨Z1515,(R (R Z6207 u41 41) u105 105),Z1515,Z1515⟩,⟨(R u48 Z2406 48),(R Z7347 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3454⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5614,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z6456,Z1770,Z1770⟩,⟨Z2736,Z7642,Z2736,Z2736⟩,Z3684⟩,⟨⟨Z1140,Z5778,Z1140,Z1140⟩,⟨Z1971,Z6684,Z1971,Z1971⟩,⟨(R u121 Z2978 121),(R (R Z7821 u41 41) u105 105),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z161,Z4920,Z161,Z161⟩,⟨Z1188,Z5823,Z1188,Z1188⟩,⟨(R Z2024 u119 119),Z6807,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3050 u115 115)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5312,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1397,Z6022,Z1397,Z1397⟩,⟨(R u112 Z2279 112),(R Z7163 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z704,Z5504,Z704,Z704⟩,⟨(R u32 Z1576 32),(R Z6284 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),(R (R Z7454 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3514⟩,⟨⟨Z1022,Z5684,Z1022,Z1022⟩,⟨Z1846,Z6528,Z1846,Z1846⟩,⟨(R Z2786 u114 114),(R Z7693 u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3794⟩⟩,⟨⟨⟨Z262,Z5053,Z262,Z262⟩,⟨(R u32 Z1221 32),Z5849,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R (R Z6866 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3109⟩,⟨⟨(R u66 Z505 66),Z5371,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u96 Z1440 96),(R (R Z6076 u41 41) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2343 u105 105),Z7242,(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3339⟩,⟨⟨Z764,Z5529,Z764,Z764⟩,⟨(R u32 Z1642 32),Z6352,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2645,(R (R Z7515 u41 41) u105 105),Z2645,Z2645⟩,Z3616⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5727,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6588 u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2843,(R (R Z7734 u41 41) u105 105),Z2843,Z2843⟩,Z3832⟩⟩,⟨⟨⟨Z293,Z5182,Z293,Z293⟩,⟨(R u121 Z1293 121),Z5866,(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨(R Z2184 u105 105),(R (R Z7016 u41 41) u105 105),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3158⟩,⟨⟨(R Z614 u75 75),Z5408,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1497,Z6148,Z1497,Z1497⟩,⟨(R u112 Z2376 112),(R Z7319 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5570,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6408,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2680 u114 114),(R Z7584 u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3653⟩,⟨⟨Z1122,Z5751,Z1122,Z1122⟩,⟨Z1946,(R (R (R Z6637 u41 41) u105 105) u119 119),Z1946,Z1946⟩,⟨(R u121 (R u113 Z2937 113) 121),(R (R Z7797 u41 41) u105 105),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩,Z3868⟩⟩,⟨⟨⟨Z353,Z5263,Z353,Z353⟩,⟨Z1348,Z5951,Z1348,Z1348⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z7088 u41 41) u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3211⟩,⟨⟨Z654,Z5459,Z654,Z654⟩,⟨(R u32 Z1531 32),(R Z6220 u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7377 u41 41) u75 75) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3460⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5628,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6472,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2748,Z7659,Z2748,Z2748⟩,Z3733⟩,⟨⟨Z1144,Z5785,Z1144,Z1144⟩,⟨Z1977,(R Z6700 u119 119),Z1977,Z1977⟩,⟨Z2988,(R (R Z7825 u41 41) u105 105),Z2988,Z2988⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28351 ok28351)
