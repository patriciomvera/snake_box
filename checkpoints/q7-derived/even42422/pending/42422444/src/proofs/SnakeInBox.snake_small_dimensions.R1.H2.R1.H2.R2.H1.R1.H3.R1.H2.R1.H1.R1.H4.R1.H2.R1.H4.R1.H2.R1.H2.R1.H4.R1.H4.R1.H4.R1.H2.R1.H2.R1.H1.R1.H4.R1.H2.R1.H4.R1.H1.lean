import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s32795 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 7527109346167288709164) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906183) (lf 1044925284308811812) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 1107994367903711254) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1207006484530069517) (lf 918841538044854318) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288703017) (lf 8855419042361449857082) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 1157562559697469558) (lf 13893165199) (lf 13893165199)) (node (lf 139104664461525) (lf 1126035154961088538) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 679959) (lf 8043618169236979400728) (lf 679959) (lf 679959)) (node (lf 12416524441) (lf 9298276037806919712880) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 6272640659568023879692) (lf 135804653068499) (lf 135804653068499)) (node (lf 8389615677) (lf 8560199085085080240196) (lf 8389615677) (lf 8389615677))) (node (node (lf 104464343359630) (lf 9297978755151535980574) (lf 104464343359630) (lf 104464343359630)) (node (lf 2105535) (lf 1107974028549603342) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 7748524301755060109326) (lf 14832804045) (lf 14832804045)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064430763) (lf 9150539918246993887276) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1486237360290627659) (lf 1157560355305472038) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925323) (lf 747687700647411738) (lf 1925323) (lf 1925323))) (node (node (lf 112711552966797) (lf 7600761199080276983824) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855234388183685070992) (lf 7896161336625625464904) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 747672307484540936) (lf 14027432137) (lf 14027432137)) (node (lf 8523800631) (lf 9002920925262728740900) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 9297933718055750565916) (lf 3691192343) (lf 3691192343)) (node (lf 1126004373065261226) (lf 891801246032773128) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901657) (lf 8560235083095773691916) (lf 8120901657) (lf 8120901657)) (node (lf 17114783935) (lf 9224416980828165046342) (lf 17114783935) (lf 17114783935))) (node (node (lf 160531650773029) (lf 9298077834343338311710) (lf 160531650773029) (lf 160531650773029)) (node (lf 1613893) (lf 141300532297750) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 9076897040647423164430) (lf 14967070879) (lf 14967070879)) (lf 3260715))) (node (node (node (lf 92918464454791) (lf 3277175) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460059301) (lf 9371864819434403758126) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241755211) (lf 1157559257807093828) (lf 6241755211) (lf 6241755211)) (node (lf 17114734799) (lf 1098969576328445978) (lf 17114734799) (lf 17114734799))) (node (node (lf 87420906365063) (lf 7527055287578597376016) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 9150566957436944203852) (lf 16443220149) (lf 16443220149)) (node (lf 119861130453186) (lf 8560235080896750436360) (lf 119861130453186) (lf 119861130453186)) (node (lf 113643749955258445950812216) (lf 9076680881059448520742) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859676187) (lf 9371783744745506291740) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 1157518572118163468) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 1125977980355657742) (lf 67626341195803) (lf 67626341195803)) (lf 3449251)) (node (node (lf 1324087980348211239) (lf 7379517376979811090472) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 7822338331541218279556) (lf 141298653020186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 891802890870751254) (lf 1810641) (lf 1810641)) (lf 3506497))) (node (node (node (lf 7379454317793767399558) (lf 3506557) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524510375) (lf 7896134305132256542774) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 1157552661139882058) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 1044943972181000218) (lf 16174948529) (lf 16174948529))) (node (node (lf 44531361898505) (lf 6346382606463792283672) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974287311014) (lf 9298122900026426048596) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368581) (lf 738667307118837772) (lf 14564368581) (lf 14564368581)) (node (lf 1702429936701104186) (lf 8560172049193664806954) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12684861581) (lf 7379454321087469649950) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 141296773840910) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253867210) (lf 7305658328797149446158) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490065)) (node (node (lf 89464347826477860678582280) (lf 8855401018067335692328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120453701) (lf 141303619682330) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 882798990016725014) (lf 16443547813) (lf 16443547813)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 8560118005452542083208) (lf 8855337969871575646252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 1157560355171254308) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899561) (lf 1098989367538040854) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112709673787531) (lf 1144026468625399884) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703081) (lf 9150666026733141884986) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 7453124191697502322696) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982748852) (lf 9076545771971115532324) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12147957893) (lf 9371864807339775852568) (lf 12147957893) (lf 12147957893)) (node (lf 67624193450027) (lf 10805583898) (lf 67624193450027) (lf 67624193450027)) (node (lf 999917878962176198) (lf 8560036924712169029644) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153060609606975676) (lf 9076743947946906239044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999903581619609742) (lf 7896044219945569435678) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105533) (lf 10804740118) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 9224263827654508593166) (lf 14832738461) (lf 14832738461)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9298122878036193493036) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1157533967294447658) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 909817289648668698) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046286980976582794) (lf 7526983229984559317008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1491124) (lf 9150548940839411433544) (lf 1491124) (lf 1491124)) (node (lf 14027399313) (lf 945830694041632776) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 9076743930354720194596) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3691241495) (lf 7600842270470639566876) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 1157552656710696968) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 9224416948942327840780) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 9076743951245441122378) (lf 1056893) (lf 1056893))) (node (node (lf 125905692598437) (lf 8043744273325080887326) (lf 125905692598437) (lf 125905692598437)) (node (lf 178126521434181) (lf 141301337702422) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587343) (lf 93461307146262) (lf 17114587343) (lf 17114587343)) (lf 3391797))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915460010125) (lf 9371765743541136310324) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 945864784204152902) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114685615) (lf 891806189405683738) (lf 17114685615) (lf 17114685615))) (node (node (lf 113810124955787) (lf 9371765723749927010320) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9298239989218691383372) (lf 12416622757) (lf 12416622757)) (node (lf 64327672045637) (lf 6051171644292049518604) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775456473) (lf 9076689888258703278118) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959676955) (lf 9298077833243826683932) (lf 3959676955) (lf 3959676955)) (node (lf 16980091037) (lf 909815644810723340) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 891790796242763790) (lf 67626072629275) (lf 67626072629275)) (lf 3211529)) (node (node (lf 100617059360903) (lf 8043618178033072422952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 108862456250394) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 1098968476816801814) (lf 2105561) (lf 2105561)) (lf 3195205))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904807) (lf 9150666024534118629430) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 1044950573076250706) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 945866977925742618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 6862900447727854010392) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 9298276022413756923988) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 891789696731136012) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 9076689890457726533674) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 17044242358287) (lf 7822194193255813709854) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 1157516373229092878) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868874) (lf 9002758783581515202574) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424537)) (node (node (lf 92919941079177) (lf 9371927866530652176424) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 141303753916442) (lf 57729259986953) (lf 57729259986953)) (node (lf 860231) (lf 1044928579017981974) (lf 860231) (lf 860231)) (lf 3293515)))) (node (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 8043699245025388494892) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 1157518573862993958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 1098993765584617494) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702673) (lf 9372062984415078187066) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 9224011622776840503304) (lf 5436448785) (lf 5436448785)) (node (lf 9298276040562678857908) (lf 7748398213060121411620) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670941) (lf 6862900449926877265948) (lf 14295670941) (lf 14295670941)) (node (lf 94905178124558541550600218) (lf 1157503178686709768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568553951430) (lf 8560054939110678544396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827243728991) (lf 7748542346939895201862) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 270361) (lf 9297996769550045495326) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 91262015512598) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 9076707889463073259534) (lf 8523604059) (lf 8523604059)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 4094009387) (lf 9150666019036560490540) (lf 4094009387) (lf 4094009387)) (node (lf 8043708269824413548682) (lf 1157560355573907498) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389238829) (lf 1107975676205760538) (lf 8389238829) (lf 8389238829))) (node (node (lf 25840603766799) (lf 9297915697060171284496) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299813) (lf 9371927884122838220872) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839167571) (lf 7748380183268449107976) (lf 5839167571) (lf 5839167571)) (node (lf 139654621749430) (lf 7305676356389798494246) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 10330573028833030774806) (lf 9371765730346996776988) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094009373) (lf 88520081457164) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 765690004797308942) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 9003056058540317540434) (lf 2105597) (lf 2105597))) (node (node (lf 125906229502117) (lf 9371927861033094037534) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 141303619682326) (lf 112713432342661) (lf 112713432342661)) (node (lf 729169) (lf 115454224056342) (lf 729169) (lf 729169)) (lf 3473723))) (node (node (node (lf 92919001391241) (lf 3162491) (lf 92919001391241) (lf 92919001391241)) (node (lf 846773498580123788) (lf 9372026952319524274228) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1044943976006484038) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957100495022) (lf 1107978974740693018) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 7600770206283894702214) (lf 7600977371862391160848) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424633159703) (lf 9372081008709192351820) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 738667307118805004) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302006923448) (lf 9224281855247157641254) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 1157552656979132428) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 6272631653468280750094) (lf 121510733439179) (lf 121510733439179)) (lf 3293453)) (node (node (lf 100067236438150) (lf 7896107275837910876200) (lf 100067236438150) (lf 100067236438150)) (node (lf 113812943986823) (lf 141300800765978) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 882796790993436694) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342661))) (node (node (node (lf 909820592747806859) (lf 981891931620196380) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745452175) (lf 8043681238323460374586) (lf 11745452175) (lf 11745452175)) (node (lf 14027448463) (lf 1157562557281550418) (lf 14027448463) (lf 14027448463)) (node (lf 1675407239156768820) (lf 1044950569250865178) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 97316511015049) (lf 6346436649659320827928) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639513) (lf 9298276023513268551766) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 1107962482066145292) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663447770) (lf 9076743933653255077930) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 52228882915343) (lf 6862972508620426952734) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056831) (lf 1157533965415399438) (lf 1056831) (lf 1056831)) (node (lf 8389369941) (lf 7453250295785603809294) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 101716168335497) (lf 6862972516317008347180) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877768) (lf 1157516374705487908) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 581671) (lf 891820483057057814) (lf 581671) (lf 581671)) (lf 3227987)))) (node (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 163831125229611) (lf 8043708252224643252268) (lf 163831125229611) (lf 163831125229611)) (node (lf 8560262142083443769480) (lf 1157540564095877158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992018976014504) (lf 1108013059601661974) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112711552868493) (lf 6346382602065745772560) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 9298077857433082495048) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 891787497707847688) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 7748524313849688014884) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 116560313417880) (lf 9297870667660967264284) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325099) (lf 1157515273314795528) (lf 12819325099) (lf 12819325099)) (node (lf 8120901717) (lf 7748524300655548481548) (lf 8120901717) (lf 8120901717)) (node (lf 17114816759) (lf 9076743949046417866822) (lf 17114816759) (lf 17114816759))) (node (node (lf 1319065) (lf 7600977379558972555294) (lf 1319065) (lf 1319065)) (node (lf 1614019) (lf 93469293232150) (lf 1614019) (lf 1614019)) (node (lf 8523603999) (lf 9076743918260092289038) (lf 8523603999) (lf 8523603999)) (lf 3522857))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020201997) (lf 9372062976718496792620) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 1157540566109143108) (lf 1679437) (lf 1679437)) (node (lf 200119438377004) (lf 891803990382395418) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 1215997190170869775) (lf 7600833256674315042832) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1515701) (lf 9372081006510169096264) (lf 1515701) (lf 1515701)) (node (lf 120410953392339) (lf 7748515291257270468616) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 7305793449980110340134) (lf 2039929) (lf 2039929))) (node (node (lf 14563877001) (lf 8043618171436002656284) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 738678858970333196) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 945833992576483342) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 1026919682362613892) (lf 9372080983420424912926) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 141298250317850) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 137447140966422) (lf 1827025) (lf 1827025)) (lf 3375425))) (node (node (node (lf 6198790635083801870468) (lf 3277179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189349391) (lf 9150485880549023481910) (lf 26941189349391) (lf 26941189349391)) (node (lf 936861435992506508) (lf 1157559257941311558) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584161841) (lf 1044942872669356058) (lf 7584161841) (lf 7584161841))) (node (node (lf 7600842271574514024582) (lf 9371864802941729341456) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802102669479) (lf 9372026966613175435342) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 891789696731103244) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979451) (lf 9076843010646034153510) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164982626875817996) (lf 9371927859933582409756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819325111) (lf 1157562552583929868) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 9002749776382260445198) (lf 138003676356819) (lf 138003676356819)) (lf 3375377)) (node (node (lf 57727112241161) (lf 9371864816135868874792) (lf 57727112241161) (lf 57727112241161)) (node (lf 927851487757353094) (lf 141301337702426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16443580645) (lf 1044926379994693654) (lf 16443580645) (lf 16443580645)) (lf 3424585))) (node (node (node (lf 42334217707533) (lf 927848736225869854) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 9371864826031473524794) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972619) (lf 1108019659557224564) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028021) (lf 1099005860212703258) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 8043555118842196099096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9372026973210245202010) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 7305649320498383061004) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 9076897056040585953322) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431767) (lf 7527091324072197799966) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564861) (lf 1157540562485264398) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 9224137726864941989902) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 128104984289445) (lf 9150395803058917769260) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 1157532867380150308) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 909835981346619414) (lf 8121032777) (lf 8121032777)) (lf 3473749))))) (node (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 7600896322462261133356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 1157552658589745188) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1126008766681628694) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1207006484530167821) (lf 1144021519950659638) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288702993) (lf 9150566947541339553850) (lf 3288702993) (lf 3288702993)) (node (lf 14966972559) (lf 7748263089678137262088) (lf 14966972559) (lf 14966972559)) (node (lf 139104664461493) (lf 7231871364596804927524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 679963) (lf 9298059816646293913624) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 9372063014101892137072) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 7231871351402665394188) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566525) (lf 9076707919149887209540) (lf 8389566525) (lf 8389566525))) (node (node (lf 122056529404046) (lf 9371765731446508404766) (lf 122056529404046) (lf 122056529404046)) (node (lf 1548473) (lf 1157560353694859278) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 8560181040999756775438) (lf 16980353237) (lf 16980353237)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981860438154) (lf 9298113870836938735660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181424653697099) (lf 1125991177113255974) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925291) (lf 765702099425329178) (lf 1925291) (lf 1925291))) (node (node (lf 6346382602072256233604) (lf 8043483056850111528976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856885) (lf 8855392028460266979400) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 882780298318921736) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 9076707901557701165092) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 6715398554930970476572) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 1157533965012746248) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 9002956940865608237068) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 9076897071433748742214) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160532187643941) (lf 9371864810638310735902) (lf 160532187643941) (lf 160532187643941)) (node (lf 1459212463857270853) (lf 111061479538710) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 9224480000436622770190) (lf 14967038159) (lf 14967038159)) (lf 3309867))) (node (node (node (lf 110510650499207) (lf 3375481) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 9298113871936450363438) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996941) (lf 1157560357318737988) (lf 5167996941) (lf 5167996941)) (node (lf 17114734767) (lf 1107976775717404698) (lf 17114734767) (lf 17114734767))) (node (node (lf 96216999387271) (lf 7527091316375616405520) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482917) (lf 9298140910026889052236) (lf 1482917) (lf 1482917)) (node (lf 1744981) (lf 9002956938666584981512) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 7748524314949199642662) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 8043681221830785957916) (lf 3959660571) (lf 3959660571)) (node (lf 16980091061) (lf 882794047046451212) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 738668406630465550) (lf 67626072694859) (lf 67626072694859)) (lf 3482023)) (node (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 107762944606234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 909817289648668694) (lf 2105565) (lf 2105565)) (lf 3522881))) (node (node (node (lf 7379454317793767399556) (lf 3359103) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702699) (lf 9150512902146787754038) (lf 11879702699) (lf 11879702699)) (node (lf 43435743043599) (lf 1157559258209747018) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011328954544) (lf 1098987168514752538) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 44531361882121) (lf 6862891440528599253016) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 9298140914424935563348) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 747674506507796492) (lf 14832804037) (lf 14832804037)) (node (lf 1702428837122097210) (lf 7748524317148222898218) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14832345229) (lf 6862963501421172195358) (lf 14832345229) (lf 14832345229)) (node (lf 12819292319) (lf 738678859104550926) (lf 12819292319) (lf 12819292319)) (node (lf 1126021967399051474) (lf 7453232281387094294542) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3522833)) (node (node (lf 89464347826477860678565896) (lf 9150548923247225389096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933166964805) (lf 135247849332762) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 891806189405683734) (lf 15369543845) (lf 15369543845)) (lf 3195211)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 9150485875051465343020) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 1125990077601628196) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 1107996566926999574) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 1117024662070427760) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703057) (lf 9298239979323086733370) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 7748272096877392019464) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 7231889378995314442276) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295441541) (lf 9372026936926361485336) (lf 14295441541) (lf 14295441541)) (node (lf 67624193450011) (lf 141302814277665) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568621101266) (lf 9076545758776975998988) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153060609606779068) (lf 9003056050843736145988) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1318945) (lf 8043618172535514284062) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 17247191062) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 7748542316153569624078) (lf 16980353181) (lf 16980353181)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 3288703019) (lf 9371909854331165917228) (lf 3288703019) (lf 3288703019)) (node (lf 113813212455051) (lf 1157540564364312618) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389533773) (lf 945846087204503578) (lf 8389533773) (lf 8389533773))) (node (node (lf 7527046286980775231620) (lf 8043492064049366286352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1523892) (lf 8855419050058031251528) (lf 1523892) (lf 1523892)) (node (lf 16174948497) (lf 1098953083653931016) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 9224317882944665042980) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 8043564128240474112028) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 1157559253780561928) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 78067070582798) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 9003056054142271029322) (lf 1056889) (lf 1056889))) (node (node (lf 99517145063557) (lf 8855419026968287068190) (lf 99517145063557) (lf 99517145063557)) (node (lf 178126521466949) (lf 127554154201110) (lf 178126521466949) (lf 178126521466949)) (node (lf 14966972575) (lf 107756703137814) (lf 14966972575) (lf 14966972575)) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3473785) (lf 92918464454789) (lf 92918464454789)) (node (lf 6936768500368374268044) (lf 8043618184630142189620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 945864782056669254) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114456239) (lf 909820588183601178) (lf 17114456239) (lf 17114456239))) (node (node (lf 113811198697611) (lf 7527109330774125920272) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058213) (lf 9372026965513663807564) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429731908) (lf 6272532573176966791180) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775456441) (lf 7748542329347709157414) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107160603) (lf 9371864809538799108124) (lf 6107160603) (lf 6107160603)) (node (lf 4228341815) (lf 945844441829752844) (lf 4228341815) (lf 4228341815)) (node (lf 104575551798932480008470554) (lf 945833992576516110) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3326217)) (node (node (lf 100067236446375) (lf 9297996775047603634216) (lf 100067236446375) (lf 100067236446375)) (node (lf 5839118407) (lf 108860308766746) (lf 5839118407) (lf 5839118407)) (node (lf 1777825) (lf 1107975676205760534) (lf 1777825) (lf 1777825)) (lf 3227973))) (node (node (node (lf 11476787339) (lf 878288798419763216) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 9372026953419035902006) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448523) (lf 1157552661676752978) (lf 14027448523) (lf 14027448523)) (node (lf 66528305913909) (lf 1044946171204288538) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 7526983234382605828120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 9372081013107238862932) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 909804095509053452) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204578791611) (lf 9224263843047671382058) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 34636696870935) (lf 8043555122140730982430) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 1157518572252381198) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 9076545759876487626766) (lf 6241869909) (lf 6241869909)) (lf 3473689)) (node (node (lf 128104447402149) (lf 9372026945722454507560) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 137449758998554) (lf 44535120437257) (lf 44535120437257)) (node (lf 860199) (lf 1098971775351734294) (lf 860199) (lf 860199)) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577880981547) (lf 9150503889449974857772) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7969930299079227113608) (lf 1157532867514368038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 1108000964973576214) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112709673787525) (lf 6346364587667236257808) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 9372080998813587701818) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 738665108095549448) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 9076563786369625047076) (lf 2023543) (lf 2023543))) (node (node (lf 14295670917) (lf 7526983236581629083676) (lf 14295670917) (lf 14295670917)) (node (lf 12685107371) (lf 88519813021704) (lf 12685107371) (lf 12685107371)) (node (lf 8120901719) (lf 9076563773175485513740) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 8560199086184591867974) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 9371783745845017919518) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 91270269943830) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 9224281842053018107918) (lf 6376087583) (lf 6376087583)) (lf 3408169))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251149) (lf 9298239971626505338924) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 1157562554597195818) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 200119438671948) (lf 1125990074983677978) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 43432789811215) (lf 6420241635954756255760) (lf 43432789811215) (lf 43432789811215)) (node (lf 1387172460931514421) (lf 9298239987019668127816) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6107603027) (lf 9076545756577952743432) (lf 6107603027) (lf 6107603027)) (node (lf 1144050661371592886) (lf 7748398214159633039398) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84628054252200188107210760) (lf 7527109337371195686940) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 141296639590412) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 882783596853772302) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 9076843034835289964626) (lf 2105593) (lf 2105593))) (node (node (lf 810742502202318980) (lf 9298239963929923944478) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125908377215173) (lf 141303753916438) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 127550328356886) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506491))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 846771849111306380) (lf 9372080995515052818484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1044943973859000390) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084542638) (lf 891820483057057818) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7600842263877932630150) (lf 7896125277042280857616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544570728470) (lf 9150548944137946316878) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368595) (lf 747674506507763724) (lf 14564368595) (lf 14564368595)) (node (lf 9445854496202495295672) (lf 8560235097389424853030) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33537051025421) (lf 8855419025868775440412) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309023) (lf 1157559254048997388) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 7305649321597894688782) (lf 138003542139091) (lf 138003542139091)) (lf 3326221)) (node (node (lf 1384489) (lf 8043681228427855724584) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 115454224113690) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 891803990382395414) (lf 1925349) (lf 1925349)) (lf 3162439))) (node (node (node (lf 1155085) (lf 878297595452440606) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 8043699252721969889338) (lf 12819226791) (lf 12819226791)) (node (lf 122609439695047) (lf 1157559260223012968) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675405039931916340) (lf 1098993765584617498) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114910844559503) (lf 6715389545532692463640) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 9372081014206750490710) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1125976880844062732) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663447738) (lf 9003056036550084984874) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 52231030431771) (lf 8043564129339985739806) (lf 52231030431771) (lf 52231030431771)) (node (lf 499761) (lf 909815644944941070) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 7748398200965493506062) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 128105521160359) (lf 7527055302971760164908) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 765702107411333156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 945863679390810134) (lf 1908841) (lf 1908841)) (lf 3277139)))) (node (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 8855364991469339918380) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443753096) (lf 1044926383820439590) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020815994978472) (lf 1126027458379579414) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 95118293049477) (lf 6420169578360718196752) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653521) (lf 9371864833728054919240) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 909801896485765128) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 8560181053094384680996) (lf 8121147447) (lf 8121147447))) (node (node (lf 116560313385092) (lf 9371657643955939688476) (lf 116560313385092) (lf 116560313385092)) (node (lf 16845889723) (lf 1157516372826439688) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 8560181039900245147660) (lf 5973385241) (lf 5973385241)) (node (lf 17114816735) (lf 9224317901636362715206) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319057) (lf 7822338308443889827870) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 141298653020182) (lf 1630403) (lf 1630403)) (node (lf 14967070935) (lf 9224317870850037137422) (lf 14967070935) (lf 14967070935)) (lf 3162411))) (node (node (node (lf 1188989886728896521) (lf 3342709) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4094009357) (lf 9372080991117006307372) (lf 4094009357) (lf 4094009357)) (node (lf 5436448843) (lf 1044942876494856260) (lf 5436448843) (lf 5436448843)) (node (lf 17114734827) (lf 909818389160312858) (lf 17114734827) (lf 17114734827))) (node (node (lf 1216014782356914191) (lf 7895981161854204739600) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16443187381) (lf 9371900864724097204300) (lf 16443187381) (lf 16443187381)) (node (lf 981902380739748034) (lf 7748524298456525225992) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440393833) (lf 7453367402570055188518) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972878685320454280) (lf 8855274910680699322396) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 1157515273583230988) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278219) (lf 1044913185855029262) (lf 51133398278219) (lf 51133398278219)) (lf 3318163)) (node (node (lf 1026919682631049348) (lf 6420241649148895789096) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 91270269943834) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 747687700647411734) (lf 2105567) (lf 2105567)) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 3309947) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 9371846809433940754486) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769868) (lf 1157560357452955718) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161131920359472) (lf 1107993268392067098) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9298276019115222040654) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 945832893064855564) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727731871803) (lf 7305793452179133595690) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958042) (lf 9372026939125384740892) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325103) (lf 88520215674894) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 9076536752677232869390) (lf 138003676356811) (lf 138003676356811)) (lf 3408145)) (node (node (lf 26940786647049) (lf 8855364989270316662824) (lf 26940786647049) (lf 26940786647049)) (node (lf 963880284776317062) (lf 127554154201114) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 1098969576328445974) (lf 15638241477) (lf 15638241477)) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 981891931754414110) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 8043708259921224646714) (lf 3288719401) (lf 3288719401)) (node (lf 13893197967) (lf 1157560360539963508) (lf 13893197967) (lf 13893197967)) (node (lf 136905641205973) (lf 1108013059601661978) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252850312) (lf 7527091320773662916632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 9298276025712291807322) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 7453223273088327909388) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615733) (lf 7748524331441874059332) (lf 8389615733) (lf 8389615733))) (node (node (lf 86441664234464075638292494) (lf 7896026205547059920926) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 1157552657113350158) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 7453367389375915655182) (lf 14832853197) (lf 14832853197)) (lf 3522845)) (node (node (lf 101716168319113) (lf 9297969755648862617644) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 891802896977936420) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 945864778902454294) (lf 66528037642313) (lf 66528037642313)) (lf 3490133))))) (node (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123428) (lf 8043618180232095678508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 1098968479837356068) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 945866977925742614) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720907) (lf 981891933633462330) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703085) (lf 9298140900131284402234) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 639585915353808904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 134705544077493) (lf 7305658340891777351716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147990681) (lf 8043699234030272217112) (lf 12147990681) (lf 12147990681)) (node (lf 1531963) (lf 9372081028500401651824) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 7305658327697637818380) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 8560235113882099269700) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122058542678175) (lf 7527109338470707314718) (lf 122058542678175) (lf 122058542678175)) (node (lf 1548465) (lf 1125988427059118094) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 9002902898769591320590) (lf 14832803997) (lf 14832803997)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204810) (lf 8043744281021662281772) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 181425459003467) (lf 1157562554328760358) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846250187) (lf 882795691481792538) (lf 16846250187) (lf 16846250187))) (node (node (lf 7526974222789667537028) (lf 6346391609265000529936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12483739828) (lf 9298113886230101524552) (lf 12483739828) (lf 12483739828)) (node (lf 14027432081) (lf 891787497707880456) (lf 14027432081) (lf 14027432081)) (node (lf 13798732086666477617206) (lf 9224281854147646013476) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 47830836387863) (lf 6862972507520915324956) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 1157540562082611208) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 9224317869750525509644) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 9224480031222948347974) (lf 2105473) (lf 2105473))) (node (node (lf 160532187676709) (lf 8043708244528061857822) (lf 160532187676709) (lf 160532187676709)) (node (lf 1459212463857270853) (lf 141300800765974) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 90162369609750) (lf 17114587351) (lf 17114587351)) (lf 3326251))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059277) (lf 9372026949020989390894) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 1157562556342026308) (lf 5167947789) (lf 5167947789)) (node (lf 16174932143) (lf 1125991174495322138) (lf 16174932143) (lf 16174932143))) (node (node (lf 113809185431687) (lf 7896026197850478526480) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 9371927886321861476428) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 9076743914961557405704) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955257345633878072) (lf 8560181054193896308774) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107144219) (lf 7600977378459460927516) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 1157532865769537548) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 747675606019424270) (lf 50033349713947) (lf 50033349713947)) (lf 3514795)) (node (node (lf 96218610196615) (lf 9150404808059149271080) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 141300398063642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 945846087204503574) (lf 1810593) (lf 1810593)) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 11879702695) (lf 9371900852629469298742) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720623630) (lf 1157562556744679498) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 2007157) (lf 1107994367903711258) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 7526974227183351070744) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639543) (lf 9298239993616737894484) (lf 8120639543) (lf 8120639543)) (node (lf 16443416773) (lf 765688905285713932) (lf 16443416773) (lf 16443416773)) (node (lf 140204713140459) (lf 8560181056392919564330) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14832607389) (lf 7379472335485979164702) (lf 14832607389) (lf 14832607389)) (node (lf 17114325175) (lf 1157515273717448718) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967399051466) (lf 7748380186566983991310) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3375385)) (node (node (lf 97318121824421) (lf 9150566937645734903848) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 135250735710234) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867796758692) (lf 909820588183601174) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3244363)))) (node (node (node (node (lf 106661890015364) (lf 3375457) (lf 106661890015364) (lf 106661890015364)) (node (lf 8560118009301034107016) (lf 7600977387255553949740) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 1157562554194542628) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 1126010965704917014) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112710479093899) (lf 1144046259834699888) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 9372026955618059157562) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 9002650693891923230728) (lf 5436465169) (lf 5436465169)) (node (lf 1117027413064843444) (lf 7305676355290286866468) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 14295670937) (lf 9372080980121890029592) (lf 14295670937) (lf 14295670937)) (node (lf 67623924883483) (lf 141304022384673) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108004270019068102) (lf 7305676342096147333132) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609204125884) (lf 9076843027138708570180) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270367) (lf 8855274911780210950174) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 90170758299670) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 8560199055398266290190) (lf 6376087639) (lf 6376087639)) (lf 3326245))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 9298140892434703007788) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439435) (lf 1157552658992398378) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389533741) (lf 1044925280483049498) (lf 8389533741) (lf 8389533741))) (node (node (lf 7527046286980976582788) (lf 9297870661063897497616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1523894) (lf 9150566955237920948296) (lf 1523894) (lf 1523894)) (node (lf 8855378520966094717072) (lf 1107960283042889736) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 9076843009546522525732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 6863008536317934354460) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1157560353292206088) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 738668406630432782) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 9076843030437243453514) (lf 1056881) (lf 1056881))) (node (node (lf 125906229469349) (lf 9150566932148176764958) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 141302814277654) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 108856348983318) (lf 17114587295) (lf 17114587295)) (lf 3359031))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 846773498580123812) (lf 9371864822732938641460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 1157540566243360838) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084772046) (lf 945849385739436058) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 113811198697607) (lf 8043618164838932889616) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154597) (lf 9298276018015710412876) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 7748272099076415275020) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641238745) (lf 8560199068592405823526) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738740763) (lf 8043708243428550230044) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 1157540562351046668) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 1107963581577773070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178765)) (node (node (lf 95668787273862) (lf 9371783751342576058408) (lf 95668787273862) (lf 95668787273862)) (node (lf 1468220762757857351) (lf 141300532297754) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 1125990074983677974) (lf 2105553) (lf 2105553)) (lf 3260741))) (node (node (node (lf 13624270987) (lf 918841536031588368) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 9372062982216054931510) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 1157559258746617938) (lf 14027448519) (lf 14027448519)) (node (lf 68727329169461) (lf 1098989367538040858) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 8043492068447412797464) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 9150666042126304673878) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 945832893064888332) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 8560199070791429079082) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915351) (lf 9150359766565317345310) (lf 52228882915351) (lf 52228882915351)) (node (lf 516157) (lf 1157532865903755278) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 9224119712466432475150) (lf 8389369947) (lf 8389369947)) (lf 3490073)) (node (node (lf 97318121824393) (lf 9372062974519473537064) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 141304022384666) (lf 57729259970569) (lf 57729259970569)) (node (lf 974919) (lf 1107978974740693014) (lf 974919) (lf 974919)) (lf 3359055)))) (node (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 163830319906859) (lf 9298077842039919706156) (lf 163830319906859) (lf 163830319906859)) (node (lf 8560226109437932765320) (lf 891803996489564198) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621449416) (lf 1126015363751493654) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 95118293082253) (lf 7526956208386795044880) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 7600977402648716738632) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 765686706262425608) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 7748515306650433257508) (lf 8523817079) (lf 8523817079))) (node (node (lf 98966516727940) (lf 7600770212876601507868) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845873339) (lf 141296371154952) (lf 16845873339) (lf 16845873339)) (node (lf 5973401625) (lf 7748515293456293724172) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 8560235114981610897478) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319071) (lf 9150485867354883948574) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 91268122460182) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 8560235084195285319694) (lf 6376054815) (lf 6376054815)) (lf 3424553))) (node (node (node (lf 40133852274697) (lf 3228021) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703013) (lf 9372026947921477763116) (lf 3288703013) (lf 3288703013)) (node (lf 8634058123378647646346) (lf 891820489163980868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 200119438671916) (lf 765703198936973338) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 43433863553039) (lf 6862963493724590800912) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 9372026963314640552008) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6107619411) (lf 7748398197666958622728) (lf 6107619411) (lf 6107619411)) (node (lf 136356019486902) (lf 8560054953404329705510) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10330573028833030774792) (lf 7600896313666168111132) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 88520081489932) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 891790796242731022) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 9224416987425234813010) (lf 2105585) (lf 2105585))) (node (node (lf 1026919682631073957) (lf 9372026940224896368670) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907571875973) (lf 141304022384662) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 134148203429910) (lf 1827037) (lf 1827037)) (lf 3522875))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580074636) (lf 8043618185729653817398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 1157552660871446598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139653681889454) (lf 909834881834975258) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 7600842271574581174410) (lf 8043699229632225706000) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639143) (lf 9371909873022863589454) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 765688905285681164) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 9076743931454231822374) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 9150566931048665137180) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 1157560353560641548) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139083) (lf 7453223274187839537166) (lf 138003542139083) (lf 138003542139083)) (lf 3211535)) (node (node (lf 22542605918217) (lf 9371846801737359360040) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393151111) (lf 115459526115354) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876163) (lf 909818389160312854) (lf 1876163) (lf 1876163)) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 878304192522305566) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 8855355991966666555450) (lf 11745419407) (lf 11745419407)) (node (lf 13893198023) (lf 1157560359734657128) (lf 13893198023) (lf 13893198023)) (node (lf 1675407238955171892) (lf 1108000964973576218) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559501) (lf 6862963498122637312024) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639145) (lf 9150666044325327929434) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 6125057699778824273932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135045110511911098) (lf 9076843012845057409066) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 34636696838159) (lf 9297942726354516951070) (lf 34636696838159) (lf 34636696838159)) (node (lf 466993) (lf 1157536164438687758) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 9002776797980024717326) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 128104447402121) (lf 8043564137036567134252) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614661) (lf 1157518573728776228) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121098345) (lf 1044942872669356054) (lf 8121098345) (lf 8121098345)) (lf 3293523)))) (node (node (node (node (lf 1351813) (lf 3244397) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 9298086849239174463532) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1157552658723962918) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 1108019656671526934) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 112710479093893) (lf 6862891436130552741904) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 8855365006862502707272) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 945830694041600008) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 7748542328248197529636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 116560313417860) (lf 7379454319987958022172) (lf 116560313417860) (lf 116560313417860)) (node (lf 138001528610987) (lf 882794046778015752) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 9076689873965052117004) (lf 8120901705) (lf 8120901705)) (node (lf 17114816703) (lf 9003056051943247773766) (lf 17114816703) (lf 17114816703))) (node (node (lf 1351717) (lf 8043699237328807100446) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 107762944606230) (lf 1663171) (lf 1663171)) (node (lf 14967070927) (lf 9003056021156922195982) (lf 14967070927) (lf 14967070927)) (lf 3195179))) (node (node (node (lf 1188989886728962057) (lf 3211639) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318390292645) (lf 8043618181331607306286) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 1157552660737228868) (lf 5167996997) (lf 5167996997)) (node (lf 16175161551) (lf 945847186716147738) (lf 16175161551) (lf 16175161551))) (node (node (lf 1216014783430656015) (lf 8043555114444149587984) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12685058213) (lf 8855401037858544992332) (lf 12685058213) (lf 12685058213)) (node (lf 117661972979906) (lf 9224263824355973709832) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528440393785) (lf 7748515307749944885286) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2080612379) (lf 9150422815860589019164) (lf 2080612379) (lf 2080612379)) (node (lf 16980091067) (lf 1157516373094875148) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 1098956382188781582) (lf 67626206978075) (lf 67626206978075)) (lf 3350935)) (node (node (lf 1368103) (lf 6862963506918730334248) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 141298384551962) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826977) (lf 765702099425329174) (lf 1826977) (lf 1826977)) (lf 3440961))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743823) (lf 9298077847537477845046) (lf 34637770743823) (lf 34637770743823)) (node (lf 990904631520952460) (lf 1126008769299300422) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175145169) (lf 909835981346619418) (lf 16175145169) (lf 16175145169))) (node (node (lf 9346855575561) (lf 9372080975723843518480) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 9372062995410194464846) (lf 16577454263) (lf 16577454263)) (node (lf 14295916741) (lf 1044912086343401484) (lf 14295916741) (lf 14295916741)) (node (lf 69827243499579) (lf 7453367404769078444074) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 9372080982320913285148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 141296773808142) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 9224110705267177717774) (lf 138003407855819) (lf 138003407855819)) (lf 3440913)) (node (node (lf 57727112224777) (lf 9150512894450206359592) (lf 57727112224777) (lf 57727112224777)) (node (lf 963883583311200390) (lf 141302814277658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638241445) (lf 1107976775717404694) (lf 15638241445) (lf 15638241445)) (lf 3490121))) (node (node (node (lf 1206988891270283277) (lf 1080971123556745246) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719377) (lf 8043735281518988918842) (lf 3288719377) (lf 3288719377)) (node (lf 14966972615) (lf 1157562559563251828) (lf 14966972615) (lf 14966972615)) (node (lf 136905641205941) (lf 1108019656671526938) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7674638256168252833928) (lf 9371765728147973521432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9372063002007264231514) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 7748371178268217606156) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084797) (lf 8560181070686570725444) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550798358) (lf 8043600158137004769310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 1098966829294845966) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 7748515294555805351950) (lf 16980353243) (lf 16980353243)) (lf 3359007)) (node (node (lf 128105521160357) (lf 9371765739143089799212) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035271) (lf 1157533966891794468) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 1044943972181000214) (lf 66528037642281) (lf 66528037642281)) (lf 3539285))))) (node (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 8043681230626878980140) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1157559255659610148) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1044946171204288534) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95117487743115) (lf 981896882039767116) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288670225) (lf 9371927876426256826426) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 6272532570977943535624) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982748884) (lf 8560036937906308562980) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14295474329) (lf 9298077831044803428376) (lf 14295474329) (lf 14295474329)) (node (lf 67624059232283) (lf 9372081032898448162936) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 7748380185467472363532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975708) (lf 9002956971651933814852) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581619609742) (lf 7600896314765679738910) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1548449) (lf 1157562552718147598) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 9076689875064563744782) (lf 16980353229) (lf 16980353229)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 8855401020266358947884) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 181425459019851) (lf 1157532867782803498) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846250155) (lf 891802890870751258) (lf 16846250155) (lf 16846250155))) (node (node (lf 7527046280383705464964) (lf 6862900443329807499280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12483739828) (lf 8855401035659521736776) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 909801896485797896) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 8560235096289913225252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447000599) (lf 7527055294175667142684) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 1044923633363648520) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 9003056020057410568204) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 8560235117180634153034) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 9298086841542593069086) (lf 99517413531813) (lf 99517413531813)) (node (lf 178125984563269) (lf 115459526115350) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038111) (lf 91262015455254) (lf 14967038111) (lf 14967038111)) (lf 3359023))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 9372080992216517935150) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 945864778902454305) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114685647) (lf 882798990016725018) (lf 17114685647) (lf 17114685647))) (node (node (lf 113811198713999) (lf 9150404794865009737744) (lf 113811198713999) (lf 113811198713999)) (node (lf 2007221) (lf 9150666036628746534988) (lf 2007221) (lf 2007221)) (node (lf 64327403610181) (lf 9224317867551502254088) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775554793) (lf 9002902911963730853926) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50031738724379) (lf 8043699236229295472668) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 1157533965281181708) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 882783596853805070) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 100616656707719) (lf 9371765736944066543656) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 108856349040666) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 1044925280483049494) (lf 1777873) (lf 1777873)) (lf 3178821))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 11879702671) (lf 9371909859828724056118) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720590862) (lf 1044950569250865185) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867093) (lf 1126008766681628698) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 8043483061248158040088) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 9372026969911710318676) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 882782497342177292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067163867) (lf 9002902914162754109482) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224588) (lf 7527046288075924013086) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 747686058359308302) (lf 12819226783) (lf 12819226783)) (node (lf 1126020867820241098) (lf 8560036925811680657422) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3408153)) (node (node (lf 101716168335525) (lf 9298140890235679752232) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 135248588226586) (lf 40136939708425) (lf 40136939708425)) (node (lf 974953) (lf 945849385739436054) (lf 974953) (lf 974953)) (lf 3260747)))) (node (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 7896125292435443646508) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 765703206922960934) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803241) (lf 1044950569250865174) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552835723) (lf 1144052856904466556) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 9298276008120105762874) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 9076437670186895654920) (lf 7583965261) (lf 7583965261)) (node (lf 1135041811574325428) (lf 7453250307880231714852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14295474309) (lf 6346391615862070296604) (lf 14295474309) (lf 14295474309)) (node (lf 11585104751533025091610) (lf 137449759055994) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1108007568621101254) (lf 7748398199865981878284) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2089087) (lf 9224416979728653418564) (lf 2089087) (lf 2089087))) (node (node (lf 270365) (lf 9150422816960100646942) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 141298250317846) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 9002920913168100835342) (lf 6376087631) (lf 6376087631)) (lf 3211559))) (node (node (node (lf 891803995215036551) (lf 3506545) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3020251173) (lf 9371927868729675431980) (lf 3020251173) (lf 3020251173)) (node (lf 8634058124478226456770) (lf 1157559256062263338) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7583932461) (lf 1098968476816801818) (lf 7583932461) (lf 7583932461))) (node (node (lf 1171471) (lf 6346436645261274316816) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298140907827865796680) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7748371176069194350600) (lf 1728595) (lf 1728595)) (node (lf 139654621749462) (lf 7231889380094826070054) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 48929945346057) (lf 8043600157037493141532) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107765) (lf 1157503178955145228) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 747675606019391502) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 9224416983027188301898) (lf 2105599) (lf 2105599))) (node (node (lf 125905424130181) (lf 9298140884738121613342) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840344261) (lf 134151224066070) (lf 125907840344261) (lf 125907840344261)) (node (lf 761937) (lf 111055640674326) (lf 761937) (lf 761937)) (lf 3359035))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 792728653582860428) (lf 9298140896832749518900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849485) (lf 1044943972181000225) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084772014) (lf 1044928579017981978) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 6420178585566483398790) (lf 9150485859658302554128) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 76967558955020) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812229816) (lf 9076707902657212792870) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 9298086840443081441308) (lf 6107389979) (lf 6107389979)) (node (lf 4228341791) (lf 1044923633632083980) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 6125057700878335901710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 100066833784966) (lf 7600959370658021179432) (lf 100066833784966) (lf 100066833784966)) (node (lf 118211393167559) (lf 111061479538714) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 765703198936973334) (lf 1712289) (lf 1712289)) (lf 3293509))) (node (node (node (lf 13624500363) (lf 878288799225069596) (lf 13624500363) (lf 13624500363)) (node (lf 12819226795) (lf 9372080996614564446262) (lf 12819226795) (lf 12819226795)) (node (lf 114912858267791) (lf 1157560358258262098) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 1107996566926999578) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 114908697059469) (lf 9297870665461944008728) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 1044912086343434252) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004481663163) (lf 8560235099588448108586) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 34636696870927) (lf 9297933719155262193694) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 891801246435426318) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 7305676343195658960910) (lf 6241869853) (lf 6241869853)) (lf 3522841)) (node (node (lf 128104984289447) (lf 9372080988917983051816) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 747687708901818404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974887) (lf 1125993373518610454) (lf 974887) (lf 974887)) (lf 3162451)))) (node (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 163831125213227) (lf 9371864818334892130348) (lf 163831125213227) (lf 163831125213227)) (node (lf 8560262138234951729288) (lf 1157533967026012198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621449384) (lf 1099005860212703254) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 112710479126669) (lf 5829873768000938803216) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 882780298318888968) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 8560172045895129923620) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116558702772356) (lf 8043492070646436053020) (lf 116558702772356) (lf 116558702772356)) (node (lf 138001394393259) (lf 88519813054472) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 8560172032700990390284) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9002956972751445442630) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319069) (lf 9298059819944828796958) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 141298384551958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 9002956941965119864846) (lf 6375989279) (lf 6375989279)) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094009381) (lf 9298276000423524368428) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478159274122) (lf 1157533969039278148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 200118633070636) (lf 882796790993436698) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 43433863667727) (lf 7527046280379342618640) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622757) (lf 9372062992111659581512) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846528083) (lf 7453367386077380771848) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139654554370230) (lf 9076563787469136674854) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 12416393353) (lf 7896044218846057807900) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 141296639623180) (lf 12685107381) (lf 12685107381)) (node (lf 9150562459341049888920) (lf 909805195020648462) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3187075)) (node (node (lf 1026915284316102788) (lf 9298275992726942973982) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377247941) (lf 90170758299674) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 135247849275414) (lf 1827033) (lf 1827033)) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 8855337975369133785142) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1098987171535028294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 945863679390810138) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174406) (lf 9298077826646756917264) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577405111) (lf 9150666037728258162766) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206611) (lf 882782497342144524) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979483) (lf 9224317884044176670758) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478020867438799962124) (lf 9298140883638609985564) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341855) (lf 1125988426924900364) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 7748371179367729233934) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 57727112241189) (lf 9298077839840896450600) (lf 57727112241189) (lf 57727112241189)) (node (lf 963883583378350274) (lf 115457378631706) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15705342146) (lf 945847186716147734) (lf 15705342146) (lf 15705342146)) (lf 3342663))) (node (node (node (lf 42333143965709) (lf 918841536971112478) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226767) (lf 9298077849736501100602) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 1157562558757945448) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028053) (lf 1126015363751493658) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 7527046284777389129752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 9298239996915272777818) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 6272631652368769122316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052309766652090) (lf 9224416965435002257450) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 52228882882575) (lf 6863008537417445982238) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 945844441963970574) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 9076563774274997141518) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 97318121808009) (lf 7822230229749414133804) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125765) (lf 882795697723179044) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161865) (lf 1107993268392067094) (lf 7584161865) (lf 7584161865)) (lf 3391829)))) (node (node (node (node (lf 1613957) (lf 3260781) (lf 1613957) (lf 1613957)) (node (lf 102816082649227) (lf 7896161321232462676012) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033081294923) (lf 1157559255793827878) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056427) (lf 1126035154961088534) (lf 2056427) (lf 2056427))) (node (node (lf 112711552835717) (lf 7526974222785304559632) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 9150512912042392404040) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 738665108095582216) (lf 14027448465) (lf 14027448465)) (node (lf 8523800663) (lf 8560199067492894195748) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080579607) (lf 7527046286976412385308) (lf 2080579607) (lf 2080579607)) (node (lf 16845856939) (lf 1157532865501102088) (lf 16845856939) (lf 16845856939)) (node (lf 5973286937) (lf 8560199054298754662412) (lf 5973286937) (lf 5973286937)) (node (lf 17114783967) (lf 9076843028238220197958) (lf 17114783967) (lf 17114783967))) (node (node (lf 29140078370853) (lf 9150503881753393463326) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 108862456250390) (lf 1728707) (lf 1728707)) (node (lf 17114587355) (lf 9076842997451894620174) (lf 17114587355) (lf 17114587355)) (lf 3244331))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292621) (lf 9298077843139431333934) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1098986072023400516) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161519) (lf 1044926379994693658) (lf 16175161519) (lf 16175161519))) (node (node (lf 1216014783430770703) (lf 9297933711458680799248) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1548469) (lf 8855419052257054507084) (lf 1548469) (lf 1548469)) (node (lf 119860996235458) (lf 7748542312855034740744) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528306077753) (lf 8560172046994641551398) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 765700456734605324) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 1107963581577740302) (lf 52232909840411) (lf 52232909840411)) (lf 3416479)) (node (node (lf 3154452519) (lf 8043555127638289121320) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 93469293232154) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 882795691481792534) (lf 1810649) (lf 1810649)) (lf 3473729))) (node (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142112670088899641358) (lf 9371864823832450269238) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989720716) (lf 1157562556476244038) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175145137) (lf 945864778902454298) (lf 16175145137) (lf 16175145137))) (node (node (lf 44531361898509) (lf 5829873772398985314328) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 9372081009808703979598) (lf 16577388711) (lf 16577388711)) (node (lf 16443416787) (lf 1107962482066112524) (lf 16443416787) (lf 16443416787)) (node (lf 1702429936701104218) (lf 7748515309948968140842) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10478164998020239958028) (lf 6346436652957855711262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325179) (lf 88520215707662) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 6272640660667535507470) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297)) (node (node (lf 89462576903014139050622984) (lf 9298113868637915480104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 134151224066074) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1125991174495322134) (lf 16443547845) (lf 16443547845)) (lf 3539273))) (node (node (node (lf 1207006483456327693) (lf 1135014319085289502) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703087) (lf 8043744288718243676218) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 1126035157578367094) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641074869) (lf 1126034055449444378) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 221207) (lf 7527109335172172431384) (lf 221207) (lf 221207)) (node (lf 16711622837) (lf 9372081016405773746266) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 9076536751577721241612) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615709) (lf 9076689904751377694788) (lf 8389615709) (lf 8389615709))) (node (node (lf 86441664369572614550798350) (lf 9150404802561591132190) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 1157559254183215118) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 7453376396575170412558) (lf 14832853149) (lf 14832853149)) (lf 3408159)) (node (node (lf 128104447385737) (lf 7379535393577343860780) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 1157540563961659428) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 1098987168514752534) (lf 62129453998121) (lf 62129453998121)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p32795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c106862d0c56178c4fe8a5f034e0eb452486910cd22caa7ecc72f0e6a29ac3988a6f20861cbc39a8a6b0e6629b482285fd138e0154464805711fa013c024904b209217342e183950712413422f83ad075e41547ec89fd00ea059c4984fd98e5e1cd4535873314da17f44e3873107260e2412a8fd9034e1a4282ac7310e5e29bc3998a6d14ca199c39a8a6b07260e245a9862d0d2227f40d38254a09b1cbc39a8a6b092e1ccc53685210322220c03980eb0eba1d7c3a087430ed21efc409813302f224c4046800c82f31cc43978a6f0e4a16ec1ca83810aee0cd42d9837702f206144c150458e5e1cd4535873114de17342e1862d0c5627f452f9053209a411422f807301320284464893103260a2c2bb833520821d6c39f877302bd414e397873314da17241c782f1209641467dd88fca09f023c006504d8e5e1ccc5368a650e6229bc333904d16522cac2ec8686a09b1cbc3998a6d14ca14643988a6f0cce1c94362884b0e861e5c42387410eba1cd4535862b14be18b44fe85cd0b860e4c1c490492082117c12a83af0816067463981e30d22069c4e3504180e60264464819320811f4e1d487c70fa5412e17782f1138e015c47e504985120a2c4e380551191411e2e4838f1f754116397873514d61cc453783ad208718ac52f5041892e03aa81fc85f10b940f62e683950726026407e503b8cce14642b886c51fcf13347f38844a07340dc1d543a3874640de3e890358f1a0692819c78b1ff7202c3e74fd98e621cbc537873314da2994333873514d617ec52d85fd138e012402b8ffb1fb2046a3b7c7470edd40c6024804f00193dae2e98f6aa05f15dc0af4ffb97c21cbc44185bb072a0e4c1c7838907022ec40c2898302d22dfc035800d00223fec7ea88fc9ff72d4c39785cd072a0e4c1c783890022007459580fd205e301c4648033138e080c7fd826b185e092c11689fca05f2dfc39785cd072a0e4c59580fb01ba2322816c5e11ed540ae399872f0d5d3d9e21f8f66a05317342e4801b001e106a813c393070200b40158278a04b1cd439785d30c99408e39785a90ba1408630786d2a03f0a540d382028b1b1cac289858d0b650f761cd83dca01b1284806501d9fd6057a7f8c5bb0e5e3fc280dc49b001a3fcc1cc8412a0330e042dd8186a02f176c1e347138b661c4c431880ca017065c2bf900aa02b1ea415a5013832e0cec1ac8396a02317740dc500f851a0942806c3ad0825402e2ce85d09feb0e6424d859d20063fd42e884290a560f1a331c735094e198a804c1c504052d165a18b45072d401e2dd85bd072d401639a8662a00715e42bd83c6a00310a42424fff8c46193a7fec7bb06ed3fd624d8ff50ba13fee0e882029ff30e641e24ff7834e08327fac3f709093fce1cd83d100193fc624286210c9d3fbe3a388189fdb1d044234feb8b661dcc42f880e9fd3065c2c480a102cd3f9e42f87f6902b1d1440a85b29fcb16dc2424fe387a200ba431c86510c53a9675585451d493f86105802d08313f7e2ed83c4854f0c6c16d82a69fbb0c6c16d82ac8c27184c3694fdb96762ce41cb4fd9852a0cfc0d3824a9faf302c60683969fab06647dd85c9072d3f4e0af82b50eea21243d54fd18c4e175a7e7c33f052a0e5a7e6c5e308a93f2e2c3870c9823303c60883969f9300b40064fc7822a3f0c7bc4fa787323e9a7e2c65f0ca13f0e2978fba9f830b0c08a4fbf88463d967b282169f7b0664299813a9f77066409d4fb9832a0d740c04fb79016216a7dac6230bad3ece1ce8629086d3ec638c86b69f5f189c7d747af90ca1eba7d7c31f044d3eb630f85d687af0e6c1eb47178e4e1c5a7d5c85f0ee53ea6396865b06ee20ac41687be8e6f1cdc3f04fa789ba12fa42bc83f10ad3e962d9880510ca20327d1c39907f20f5a7d0c0670486028a7cfc5e10bad3e7643287fe9f37209c43287ec9f3318d47cbc79b1037214c40d4f958f361cde39b881b0c713e4e39b881b0c653d4616681ba8f3f0e4c1c480210036095239dc1bd0e6a1cc439783930702187c37886f30a720c1418f864d0c9e118412b827908f61e7c39d8b9b81fe2e6a39dc2190f461cec3f484271ea11e7e5e08f8b17a11ce639c879e9f23096c10c4f8f858606e27bdc02301a12bb60328f7a8f4b1cd43998aec8e7b1cf43d24f8d8f4a0e9c39e87d09f17109c7b282188f231cf43c8475590aa1d527c4c01d001929a639a87330bfe18045344aed8bfe180457647e5907e1f923c6c73d0f193e1e3998731058e1a227c2c22f1f0706947c0cf750f351fbe3e387ee8227044c00647f590161fd23f9c8250fe53dfe1fc86149efb31ec2628c429ef7006c0064f79803a04727bbc4db0d0d3dd642987828e9b214c3a64f73803e137408e4f718e661cc426f86869edf010c07d4f6d81da008c03280d295bb1a7456e4f6b8e661cc416286889ed310f47b3c4251eb33d641d34f658f463d8e40587e89ec301947afc02b00193d7621e8f5b884a0eac7acc7e10f8f214c3e34f578e661cbc7aac5030d5d3d4e5e88f5181fe2e927a7c0651e9b008c0064f4b80ca00327a4c43d07553d1e11781a48fab21543ea479f8f3e085a7a2c83f0f3d3d0e119844314213d0628486ae8f1f21543c74f3f8e6a1cbc136864e9e7b2ef407f8b969e770b7c3584f3989260a242ff865a9e6f0e4c1c781c30409) (ReplayFast.packedGroup 6 0x1cbc3988ad10e6a2b2c1c4825514d929260d887330e5e2b3c39a8acb149227642fe8c03207a133c1c4839304aa22242dd83950702005c0068ac5153630740ea8b29004629e2562c72f0e662b3c39a8acb149227642fe8bdc95371ccc3978acf0e6a2b2c52489d90bfa2f742dd8395070200a453ccbad030a2dec0b489a294b700cc5944a49836240f42678389072609543978889071e083410280250eeb003c00641b18e5e1cc45688735159629b48168a4903621ccc3978acf0e6a2b2c3ba89d90bfa22243988ad114b629e437d8fad18ed29e63998a4903621cd43ba861694b729240d887330e5e2b3c39a8acb0eea27642fe861718e52926399872f159e1cd4565877513b217f452480190e622b4452681b90cd217842ee8c728eeb06743978733159e1cc4568873515961c943ba8a9b0a3a17ec3168a17034e2934334832f05d61b147ec88448eeb1cbc3988ad10e6a2b2c562872f0eea015c484805511b21ccc567873115a219a452d47758e5e1ccc567873115a21cd45658b530ee91eae2e68395072602b4055806501f51dd6524801900e60674399872f159e1cc456885cd072a0e4c3ba88d901f601943d5894b015615dc19a81a7149a0bac0c78fd28f572924397873115a21cd4565809514d91dd6397873115a21cd45658a790e6a1cbc56584970516064c5248073033a1ccc567873115a21c94526832f05d6296c48482b50f521eac39f87410eb61eec3ba80e706ee4054817894aa02b02bc39987310e5e0e5408390190d16268c0b78be09fb31cfc80a4a5b8e661cbc567852105d61cc4568832f0e6a2b2c24b828b03262924039819d0e4a16ec1ca8381056a1ea439f875b0ece1eec073813106ee02bc0ba8189134529260ce87330e5e2b3c39a8acb07260e2452485fb0bfa2a6c4ec8a5b11b23f640c9903d04a2069c52687330e5e2b3c175873115a20cbc39a8acb0bfa27642fd8a9b056a1ea439f8767208600c402b8909208b148409a50438be60e4c1c7820b1e7f188c79f4fe18b9a17241c9838f00923f82820c02d041540f6397873515961cc45368ad09fb31cbc3998acf0e6a2b2c52485fd13b21cc45688b538cd22b1653c8a4c94b717341ca839300aa03f2524ca490bba1ccc39a86170e5e296c526873115a21cd45658a79834e29b63168a1694d7177439a873303d6185a52dc7330e620abc52485dd0d120e241c9872f0e6a2b2c3988ad10c5a285c1288733159e19a45248b530bba1cd4399872f0b9a0e541c9861703fe03f459588d901ba2dfc31182710c9d29261c483930e5e1cd4565873115a218b450b8251205a31cc37d8c7713fb189c398872f138f0c7c379498380520032498c3a711fb40cc0d048c98ee6217c3b348838e8620aa3fbc02901f51f7e53c86db15891efe0078254899f0e4c1c4825500ce09321f9cb23163e0f9459441798e6a1cc43978a6f14d627f4397873514d61cc453790430e5e1ccc53687f711fa0bc40c884cf14b6147439a8a6b0926220c1f980a1013224c4464828b20821d743af87410e861da43df881302f204ca1f9c8830e5e1ccc536873114de260c3348a490fee23f4178873514d6133c52d85fb0a3a124c2e685c307260e2422f8255074206740d383f3138e1f7c14481e314bf1d1c3cc49838e5e1ccc53687f711fa0bc439a8a6b099e296c2fd851d09261cc453787250b9a170c362862b1096297c3a187db11060fcc4c183a108bd220e39787f711fa133c52d8031006a40f446447f791061cbc39a8a6b0e6629b42678a5b0bf614743988a6f0e4a0e4c1c48fd9208a04340838a4912620cbc17586c50fee211412a873f033a4052822c8830e5e1ccc536873114de19a40868a489fb31cbc39a8a6b0e6227f45374a6583fe06da4c1c0730e5e1cd4535873314da133c52d85fb0a3a124c39282f10d8a211c3a087f703221d74498809511920a2c07547f780e61cbc39a8a6b0e6629b42678a5b0bf614743988a6f0fee18ac464809914bd220e397873514d61ccc53684cf14b617ec3988a6f1106299433389831fb21e7c4fec62d13f93f661e28fdf0bbe31ca4c1c7310e5e29bc3998a6d14ca1cd453584cf14b617ec44185cd0b92170c1c7862b14be115422f806900e618b44fe8099013e0284464893113060bbc17889c711fa00347e4c0451f75133e397873514d61cc453784cf20851a4639987310bbe1a1a267c72f0e6a29ac26789c70d2200c43988a6f0b920e3c31689fd207a2324019905094cf176439987310d0d144e00b800c899f1a44018872f0e6629b439a8a6b0e6229bc44185cd0b92170c1c7862d20a627f481e88c9099e115422f841b082601a4039809f014217cc49885130fee19a45248fc9203d144e397873314da220c2898a6707a600323fbc7310e5e29bc19a85770e6a29ac24b828b03261ccc5368725072a1fda4c1c7310e5e29bc19a85770e6a29ac24b828b03261ccc5368725072a199c28c87f78d8a2114423873f0e821dcc3ae881102ba039c2d98171015e40644c144cf8e5e1cc453790530e6629b439283a1075a299433385190ae23f642f986c5108a1cfc3fb84ce9fb31cc43978a6f07621cd45358691006218b44fe88830b9a17241c9838f07121064105802d03a209b482782508d231cbc3998a6d0e6a29ac3988a6f0b9a17241c9838f208a17cc2fe89c71fb2)) (q (ReplayFast.packedGroup 6 0x67c48582f10a421c942e490590a12143c2578693209a199426f86c11fce2b9a3fdc7450ff541362dd85c90e5e1cd40cf890b07020e540c489b520b2143c3498509000e1ccc58182f10a4206440398731160a223439285cd20ae048c0bc9051097e416c7f881c9005e00c409a904d0ece19a482a505b8e5e1cd44468621086d416639a872f0b9a0e541c983d5004e0f4c56c80fb156a236c01a80b31621041e39787350b760e041ca8189136a001c0cf890b111a1ccc1c9838f020e415c0928aef20b210c421990510ba6009c01683d3129618541055059800e1cbc39a888d07aa41443108434a0af1cbc39987351606067c48582f10a4206440398731160a2ec409886670cd21d9c573905594a21cfc829c1110ee6121c4ad50518e5e1cd42dd8381072a06244da8731160a1ccc58185c90a1212e4573866717c22dfc0b48bb082e31cbc39a85bb07020e540c489b50e622c143998b030b9a17242c985970b2a2be456c8aef07aa142424284b908522b9c083866717c205c45bf4fd58bba185224ac72f0e6a17341c9839501f6236c2e485bb091a12542488ad9156a0304242844d08251eee398872f0e6a2c143998b030cce19a4573810d14a11eb643287ac833f0e4c1c7838907023f5400787350e5e22343998b03033e00340228047202a008c30e89d5136a1e4e5d6875b96f60a060b48bdc83bf158c36a8704833f0e54398872f0e6a2c142dd838100ca06244da819f0363256c046808b036203020cfc18d00ca019c01880730e621cbc39a8b050e662c0c3928393070215dc19a84870ee61cfc3c987bb0eb628d482889eb05de0a041bb835506a60d3c5228179151a09e40de82a303be067c52850518e5e1cd402b8051156a236c14190508eb71cc43978735160a15dc0c68073090e1dcc39f875b00ca019c018839307120e04043808f11b6030424880eb04fa0a1c52289eb04f207a412650518e6a1cbc24a818f0eb617241c780eb006200d47dd890a9fd7063c0a085931fd60572827c5cd0b861dcc243807308bd413617886c1209704d44269049902e1db2823c3e5188613b461c498380da260a01bc5ff006d410e39a872f04ea193a4d1c6b118b5121e19a815e87e71cd4397848f090e2b621f4c9a307e630dc1f48c3c942f1854024861693ab1cd439789d50bf6285a4eac7350e5e275455a503d87260e3c7fb4a5b8bfa296a819c167022d40be3b488491021405e26181168e871d0c3af50158b9216ec1ca838f07023eec01181889fb321943be4fc980de00327b5c01f078d290600f9016919304d4464815e907b215441e4889911217547c348898e661cc41638fd301821fdc0838691111200445364889818222247b58fc9134617242e6841314813f4e2f0868893470fcc1f689a29f9322247b585c90b9a104c0608b1f186e30f41f48a409ed7176446c4a418e6a1cc43978ab90c562ad2444c7330e6222242ec86890182041c1cd87f7059a3dac00b8a6c8fef1cd4398872f0fee29045824f6b87260e2412a87f714912b3e00b8acb80d2003255dc0fd11b5222608380c1208e2222536c4cf0019285e30089ea93b317840dc48898736170c1ca8393071e0e24444820d059a00742f081bb001a04540458166911317342e4841b0e661cc4397894b0c562c1c55c890d13de17ec444410780121a445368abb142e041c4ec80c107260e3c565820d1ed63e7a565c5cd0b92106c315894a93ab17f44ea41078e661cc408381050d1500de01b8b289577242450b49d98e621cbc2e685c9072a0e4c1c789d9005603ec7dd88dd121a242453cc7310e5e1ccc5838735160a17342e4841b157217ec01a8b2893b31cc43978733160e1cd458285cd0b92104c48489d9157129b601280271499299e287869c949b1ccc398872f0b9216ec1c78381058e0aa434582e109be3d0234ec7330e621cbc583869d15e52926398872f0e6a2c141c9838904aa29063178a3a942f000450b82c70239285e00087330e5e17242dd838f0702137c1638115142e411c01385090d5e0b8415447f78e6a1cbc3fb4a1787260e3c1c48381004a3f524ecc5fb07e630f44d1c3e718a9252e39a87330c3a1cbc581890b13d62ad4300888980722ca23fbc62b036318c451a40c18e6a1ccc398872f15962b4444481b1149229e4536862d142e133c06085d9001a185c3fb80a512131764399873114ce044434448d98e6a1ccc2e685c908261852348c4e50d2103060d8872f0e6a2b2c3988ad10c5a285c2678a7911121ccc567800d01820bbc7e489d881831cd43978acb0e622b443168a1714da030404a88d9092e0a2c0c98073149217cc3998acf0e4a16ec1ca83811fa62aec28c866705661b145f08a4d108e213408287410e8a24243ae876d0262039c0b481851345030653c81b10e5e1cd4565873115a218b450b84cf11120034536807314921ccc56787250b9a0e541c9894b014a063c2bb833502be1dcc3fb873f13b218743dd8289008603ec06180c11482268c1aa82ef06ed3f4e52485f30e661cbc567873115a21c9408381111212293429082b28fef17341ca8393071e01043fb8202856719a419782b30d8a1ea442f88449f931ccc3978acf0b920e3c1788fc912113d3620583c296a70eac562d03303452a6e39a873303ea185a3b1c06b1e991d1e3a3876294f3005c536c3930362) (ReplayFast.packedGroup 6 0x1cbc2e685c907260e3c106841913de00dc55c49598e621cbc3998b07010a0e542e48393071e00b40138205027627bc52d890c928308bc601491b8bc23d42485c0850e621cbc316807512b9236e1cd801507f60f0a446c5c308bd211e2ef8ab48ee71cc4397869d0ee62bca3ddc8170ef11eae39a87330c2d1ea61fd805e8ee7049c5d947458b9a170c3a285d6899f133c4ac8941029a246a267c4cf13260504543476787260e242f082548e8b177c22f474184ae194a39fc3fb00b91a4604287330e5e2a442fe89cc899f051c09f89b0892b177c2eb40e3861a085a042c7350e5e170c1ca8389010a038c0b3895a890f0fec02d41df97a2110c59b4107803e0032071c0850e6a1cbc2dd8395070206144da810715f205042c98b3703be242c39787330e6a2c0c17885210e622c1419a8577031e021439285cd072a0e4c0ad87730e7e1d9c40781350b6600c40718aba83bf1cbc39a83810b760e540c289b5028202142e685c30f762f84444869108bd041e398872f0e6a2c1419a8577031e02142e685c3090e041c48587bb02b62f843bc88890e8a21840ef845e820f041c3978735070216ec1ca8185023e26d2248c3890726092c42e448781fe041a0efc3350aee1c942e185bb0cca177c55a81de820f0214599872f0e6a02141c48393020e095451a8239171d0f16035800c856b178c1e2419f84a2116c42e4107833a041c39f87a90e621cbc39a8b05066a1ccc581819f058629420d8c06d0019067e33482eb0569041e3978735031e1ccc5818767020e242c29082f10261041e3978735020e29443dd82c71761041e398872f0e6a2c143998b030cd20abc04285cd0b862ec4345888909ca117a042c7350e5e067c3988b05010a005c083888d001a06c40a8811485071ccc3978f3a810b125400b81070e5e1ccc39a8b03033e242c1788521032201cc3988b05111a0b0c5ba800d00ca133c09a87670ed21cfc3a087730eba121c4ad808b010a023451a88db01820a0c24880ea899f1cd439785cd072a0e4c1c78031041a03ec4f5803311b5125600b8847020e1cbc39987351606067c48582f10a4201cc3988b05111a17342e185f314d60b1c5ba800d00d229145738111092a256c2ed8335099e115446480310f552916398872f0e6a2c143998b030e4a170c2dd866720762f8463184af0a8a158457c44958e661cd44238615153612541fc872f0b9a0e4c1ca8017020e2234163800d00ca03ec46d8b75148a26d4581819f12160bc4290819100e61cc458287250b92170c08884e712b60cd424387730e7e1d9c098812515de0f3c25c8ad915f212347f544958e5e1cd42e68393072a005c083888d058e003403280fb11b601a45ba8a45136a1ccc581819f121614840c880730e622c1439285bb092a121456c8597016616cc5bf880f0cce1cfc8298ae6970f093405647978ed620b43cb48c9832223225bac7310e5e1cd458285770ae2256c0888ae6956b1ccc3988f76951b21243b440c78b9a0e541c980c701f5291608387350e5e2234520c9090a25252e3de837692130e540329018908f041c39a872f111a005c00687350e5e0e541c9838100ce01944238279203229144da80b111b60224043885d8fee0302423c7310e5e1cd458285c30b760e241c0806700ca01a45b4873b064215945c38a8d0db62be2362c5db0c2915d639a872f1ffd0dce39a872f0b9a3fc432943338e6a1ccc3978393071e18542e985dd2012193a159c69305c105c639a872f07260e040e282790c461932083c72f0e661cd4581819f12160bc429080730e622c14446838f0712041c1b98335065e0ccc4ad8a51146a04447f480950182236c2488845006200d40198ab513d63f8480f8a410c1600b446c41078e5e1ccc39a8b03033e242c178852100e61cc45828725072a041c2d785770ae215d44ad8ae701820444050809714a228d446d8669050605c480c89b505661b142f98845006a00cc55a8fe113d521160c8813501d60fce3b488490eb90ace0c88847109a1d043a2875d0f7a1db4073837702ea04c20b8c7310e5e1cd45828733160604445288669121617240158023005240341f98ab5121200d459541078e5e1ccc39a8b03033e242c17885210e4a041c015802300520fcc2f982b30d861b14349866502e2415a159c72f0e661cd4581819f12160bc4290819100e61cc458287250b9216ec1ca8381108a213439f87450ee61db4243813112b606144da812515de1424257903b05662b9c0888a5087e717342e48393071e082c20c894a82e31cd439785c90b760e3c1c0850f05c22bbc0938178820f1cbc39987351606067c4858521032201cc39285cd0b92170c2dd8395070206244da8171020e21740928aef20b212142848ad917162e9425c84dd15f21154060841f07e62dd480e87f70166256c04a88da974b1cc43978735160a1ccc5818ae70cce2f840b48b7e971717342e188891ee2177c22a485d8e5e1ccc39a8b03033e242c178852103221cc458287250b8616ec5d2813120ae1d9c332873f10ba1c1436a85651716152457c41078e5e1cd42dd8381072a06244da87331606067c48582f10a4206443988b050e4a041c2268fe715de04945ae81310ece1da439f8741209e1ef44ad80a1012e2e2c51a88db02de0a0c1bb4fe78e5e1cd42dd8381072a06244da87331606))) (q (q (ReplayFast.packedGroup 6 0x1cc42e68393072a010407d88dd006e176c39a8733071e055e1018616813b027439787310b9a0e4c020803f111e1cd42e485bb0702055c20c8a6b06e609e4311864d1f9212120abc0430e5e1cc42e68393072a010407d88dd0e662c1c0428ab90bf6055c5bd8b2901ba2d420abc09b0bc61d6a04dc0430e5e1cc42e680410e6a1ccc2e4841301362ae47ea83e8813b010c00f801d01371734398872f0b86117c5248ad0808700fc398872f111e010c52089b8808700fc398872f111e005c56587310e5e010c4ae8073010a17341c98395008203ec46e849705161cd42e185bb090a2b7c0ab8141027e2bfc54985650dde1932045c44d00d20292021c03f0e621cbc4478043001a027404d86b280871cbc3988085011602343428a3a80831cc43978733160e021401880410bf617f455c89ef0f26015c02a890d11ba0bc4290849700862112043c0730e621cbc027895d121601dc51d8ad1034e0eb408d404f872a170c1c48166808701cc042872f0e621ccc58380410bf62ae42fe89ef00aa237402b804f0b9a17242f98411072a170c1c4903300e61cc439783950b860e241d68ad100ee059c4ae40418e621cbc3998b0700861d1402187930082102c247872f0e62021c46e8193006216c440b876101d61fb441887c50f321db43998b070f5627bc02b904512191fb604287250cb51eae03987310e5e17342e183930712078c0ce845f04aa2b4403c8a3a8b63010c2478793010a1c944ad45af85de0782043c043007e1cc4397888f072a17341c9804d010e03e2247c0310e621cbc3998b07010a0e542e683930b6216bc24b848f11ba2b4407c805500a6026404b807313de243451d895d05de0cc44644793810a1cc43978289051627bc02a88dc80871cc43978ab900620e542dd8381031226e4021890d0f2622245d647938e5e1cc4021803f111e1cd4399861d03ea004402d800d0b9a0e4c1ca80f90e6a1cbc2dd838100d2019c24282790ca5010e398872f0b760e041ca8189137200fc44787350e660044020861d03ea07fc02888dd001a010c022cb65007e1cc4397888f001a29b451d8239045e2cbc0338b6a80871cc439785cd0b760e4c1c080b301622b7c523848500de09e2020c7310e5e16ec1c0839503121e4c4dc403f8e621cbc3998b07010a1c941ca85c90b760e040218ab9092617ec28e87ed0062009c0c489b9008231545d68889121a00fc02288dd13de0a2c177865b105620b442587ab0d8522260c687310e5e1ccc583851d010a17ec39285c90b760bc40928af30a1e1a4c82586c280831cc439785bb07020e543f68189137206340138031010a1ccc5838043157217ec24987350e4a010430e88dd008a0a2c486865b0e621cbc3998b0705e2147404285fb09261c942e485bb105620bc416881710961dac3ee86c302660fc43d5c69309e61eaa3f6c0850e621cbc3998b0700862ae42fd83950b9a17241c9838f01f6237409d890d006a2ca4199c7350e660ccc30e40438e6a1cc439785cd0b76010c46e888907a212143f6891b1fe11fb644483d1010a1cbc398804311ba125c14581930e662c1c39283950b9216ec1c080310092011c0c489ef121a26e42fe82ef0a42196c415882d10961dac36181330d261fb248dc0430e6a1ccc2e685c907260e3c1c084190826176c30b81c5040609e448d8959136a17c458d80dd167926d659180dd168d2566000800704861134053491b96e217c45b449098e5e1cd432948898e621cbc56f88890086237439a83950b9216ec1c783810276062448689b901662c44019865302e227ba444c08509161cbc398804311ba0a2c0c98733160e1c941ca85bb070200c4024818913de26e42fe80b30cb603a44178819902e1d82021c3950b9a0e4c7b740418e6a1ccc1ca85cd072603ec02180410c39039e145849701cd1fb609287ab8a1e2bca3adc7330e6a1852044c7310e5e2424032875b1371021e006808701121ace3598a3a8ecf151457f474585de0bc44f7805712191ace398872f010a1a163178ad081431cc4397888f0b9a170c44480a11f0e174c2ef8745159e1152050c0a10e621cbc1ca85cd07260e3c000891b0d0a00b40158027040603ec46e89590bb21eaa342c7310e5e17342e48f870bbe17642088ab907d20094526458d94de11963598772814302843b38f868303004400640a191121cc4397888f002e023c050800c82b317642eb40a191120604397873101322374050895d002e01cc447839307121a1420e8085092e064c398872f0e662c1c2e485bb202a26e42328adf08522bfc2b78593028205643b8877b10ca1f1440288190a9616342578af307aa1422232c085092e0a2c0c980b30b2e039c3ac88650fda1192342c115022e0b34342824d0efb18a42eb41818e5e1cc4444809911ba02844ae808f002e01cc4da81808ef31cd439985cd0b7612141e8861482af064c059859701ce1d643af8865105a1df43bb817f06da055a0c0c779030126d639987310b9a170c166845509ca1a2a3bcc7310e5e26d457f83950b760e042f98779030a26e24dac5c30b762e2c2b04779810a125c14581930e4a15bc0a081590ef2205c4adc82f0cb50606398872f111e0034398872f0e662c1c04283950b9a16ec1c9838f0702256401b80250046081424289ef15be17f45bd8181016626e201bc0850e62) (ReplayFast.packedGroup 6 0x194035806d007f17342e183930712067a01cc7310e5e223c0068395071e00dc2e48023027600a401c80870bb61cd439985bb07260e0401f82e10c2e40ac10185090586010626e811a807f1cbc3988395071e00dc2e480230276243401c80870e6629bc23287330e5e17242dd86b10a1d00e6398872f0e662c1c44780850b9a1724020803f007217ec2fe8ab913de40c420c4039807e0104398872f111e007c00680370e621cbc1ca85cd0b920e4c1c7802300522ca420c820b02762ae44f78039121900fe0208037015e1cc43978733160e02141ca85cd0b92170c1c4806502ce25740c7803f0bf617f455c89ef08320154018879300ae2374486849705e21484074875f105a1dac09a403f8e621cbc2e1803700ca0e241ca816700d6000c1c98b51185a027426e811d0586300c125803e813b00dc0368c6117ba1cc439785c30b7631ac2b087668087116c1e04041874200dc398872f0e662c1c44780850e4a0e542e185bb07120f2401580431572124c2fd851d07de2c2c3ec87db109220b440887f900822bb40068b5100da2f740b38c6112ba05542d9853f15fe158425784dd09962baa020c01500420102044c26b044d010e1fd872f0e6200dc01580410042223c1ca85c307122bb40b3838f05863f1a020c0370e621cbc3998b07111e02141c9838f071208344f785fd1806007c0068aed00d62d441258c2d007f08b451d40378e621cbc3998b07010a0e4c1c78037008200fc021808716f617ec2fe8ab913de0fec10640878e6a1ccc022c3f90d89010e01f803701421cc43978733160e0e542e68393010e3d5c021804511ba03ec01884030139011601f8041011201142618041007e2d945b687310e5e004400b810b021e2c44597890d12ba00d40198075020b23f41d44089814200fc5bf8041010e00dc398872f0e662c1c44783950b760e4c1c7838115d619ac52984bd03122d744dc808900220424588890d006a00cc0918ab913de29bc1e7820303862422044c03f00820112043c03f16da02845bf87310e5e17242e1808716f100fe01b83950b920e3c01f8089080604ec082412d802e019c00641058e621cbc486872f0e6217341c98395006e00fc044840301f623742dd838f070206244dc80b10166291c56f83cf15e640ac0928773162a29bc01982e1038627ba04dc0170235022601f8041006e1cc43978733160e02141ca85bb07260e3c1c080890bfa27bc106805500ae23744868189137202c40598a4715be3cdc1e7858c81131cc439783950b760e040c48bad050226e201fc03707921cc43978733160e021455c84930bf6147404d83f10fb620b43b5809d161600fc48682f1026900fe3978731007e294c0428733160e2ae42fd809b013a2c2c249851d006e0f241f887d91092204439283950b760e04086810503122eb4575895d137205dc2b985b2807f026c04287310e5e1ccc5838ab90bf60274594804100222c2c0508c731806124c28e803707920fc43ee88170f8200fc4478725072a17342dd839307020bac158800d03122eb404489b902ea03e41bb828b11b902763998735006e00fc398872f111e0f6c30e80851572124c583851d079217ec1f887db105a1dac3ee8817105e1f0442680a1072a17242dd838f070206244dc818d013a140c0968b2b02762cb448686bd026904b6398872f0b760e041ca818913720634020803f0e662c1c44780850e4a0e3c00881f5001a29b41708a3b14de0a14172835306ee1fdc11d8331046e2b444ae808d16750276398872f0e662c1c04287250b9216ec28586930d860dd432d409b8e621cbc55c83950b9a17241c9838f006203ec46e803502762432021cb7f16f61aec5c1404180821cbc39885cd07260e5402180fb11ba064c00e8037079200fc44785c90b760e3c1c0813b031224344dc803500662ae44f7809b079e2b7c48480b316ba048c53781c3058609e4006821f0555026e398872f0e662c1c29082f101420e3c1c08af3024a16545d881310eca21943ff84f70d261aec34e8bad14de29ac170404180861cc43978733160e0e542e4838f0276243429082f10081021e27384c515d50106042872f0e6217341c98395008603ec46e8497051600743998b07025a211402085f30bf617f453c8ab9010e27ba020c72f0e6217341c98395008603ec46e8037165201041fc804e80870674398872f0e662c1c042803100861e4c04e805500a627bc48685fd05de026c0c885210f2e04d204ec043006e0fec247879300621cc43978733160e021446e809d0bfa27bc02b890d05e21484422804f80e61cc439785cd0b86013c22f895d00ee2b4204ec72f0e6223740c98043091e1e4c018819d0e662c1c04287250cb620ac418882d0f8a1dac3cc809b13de015c48682f12089026e17781e2808700c401b83c90e621cbc3998b07010a1c9455c84930bf614741f887dd102e20bc02188dd0516196a021c3950b9a0e4c07c8041010a1cc43978733160e2ae42fd801d007e223c00680891759010639a87331fa900de04d872f0e6217341c98395008203ec46e87350e66027401b85db0c2a1cd439787310b9a0e4c1ca804101f6237404e80370136176c39985b10c2e17cc0218085092e0a2c58387250b9216ec1b98f3f0cb6070c4158a6f105a0b94248884b201a2bac28c86c30d26299a2d8c09b0e5e)) (q (ReplayFast.packedGroup 6 0x18da432c5e3078d217e2f18021078d215611984430c71214e0818e2090931fbc1d5483f8886108a41bc305055920ce10b83051015205e2f38816904b0bcc170481782023762405c2ab0f8b0abc0d24191910616ca01fc20f007d010e1cc8042809f064402747b78e5240ea140c51b05011ea600a87a88e7f005439f47158e664082361c2fb1f9d184e3998612831f1cac361415d831e05720adc18f02b5057e0c7815e8d831c9c38a41938e561b02075c19301d504d60c88134826306440984133832204ca382c7290e091ed63e287b48ef71f143bd4781902e1e023a9c7b70ea51d2e3db874a8ea3202c3a8480190922002403c85f100d20164328804903b209441b4813907e20723a7c83f0e9d1d2642a87489023214c41945b3902616ca407c8110b65203640785b28f8320342d943778f820dda468c7350e5e19320c6c39915d905ee0c6817a82fb06340be417f831a05fa074c19301d105de2ce8176843f066c10f410f8336043a045c01b01150ad601082b482170ce40854039802600e2073c19301cd233e1cc8f6a91930e6480148c785f6407a462c0191f4123061cc8fde911f1cc47e540fd833603f207bc19b01ed03ee0cd80fa87870e641e140f9833603e20b3c19702cd10ce1ce8432830b06540c243c187320f021e3c399078d12f61cf84bc89770e7c25d488d8e5a3ce21dfc399077d0f6e1cd83da87b30e6c1ec44bf873e12fa217c39d085d10de1ce843688630e742184435873a10d2386c7310e191b4e39986d28da31ccc36846cf8e661b3a0c1c1950305061e0ca81868e471cbc391470b8e621c2a384c7310e111c1e3988706833f066c0cf410987320422444c3451fd121660378fb290831e6461447bd83c20ddc3de879590921e52416c6f90de920ae32b84610ca11f0e1bb85b31fde1f0a3dcc377061e1ebc3dc47ff8f720dda3fcc3770f8a1f0a3fbc4810fdb00ac1ee47e98c3e1bda3eec43d074d1f6e26183a88fb32a6c46c47a790ca1e9a351c06b04d600a406c408980d60222260c39f0981196e35187330e5e196a3e7cfb70fd11eae399872f0b9216ec7a047a5898a0ea220acf3f08291e6679f8f3d0be22f3407f8ba08eaf202c3ab479790161f3c1d547658eca123a3c9c97b016623123c1c2c305511dce5f480ff17651a8e399872f0d462b740bc46a38d2e1a8c531476d92fe02cc4634601932a02cc46744918e6a12443b686010bfa2a723b6c7350e662b5c2ff8a9e8ecb1d94232476b8e621cbc2ae86f08ed320944204767904a21623b2c6a309ed1d86009875f804e00323aec0250019196e32d8ad489231cd439984908a3b317c28e8c808eb7315463a84ed18d51d161c483810e760c82359c9e50bf6274a232c73308ca1aca362c22f042d14762768c7088cb1ccc28e87a508c91aee04882548d67147455485fd13a11a76399872f010a2bf42fe89e88d0b1cd4398808515ee1b64540468190a61e0c0d045b197ba318429fc549084d13ce27985b118b513ce279853e8cb7298434c8ad28b6331342788ba089e713b42798ba88a3b1cd428e458d88c21d0229fcc6f09de2eca28ec9e10f4a2a9a247c7330e5e02144ea848f0bfe2ada28cc101172d13de39a873309ee29a452b85fd14b113de39a8733138627142fd89c089971b6436b8f8a8923276c4ee85fb139d123e399872f13aa27b2232c5fb13c5105e36e86db006d10561c7838107dd0fc600c81b687df0b8415643758e62030453b86d714e50cce21e8bc4842308cc59e403f883a170c1c4803f0b9a116c39a87310b760e04190856507e2084419981df14ea18b453b41df883a077c2a482ea86671cd4398833284230fc42e6841d0b86116c398821107de28fc36c837487e310742e185bb0aca1cc41f881df05d6152417743f1883a170c2dd85650b9a116c1ca837487df10740ef830d05d50e5650086dd14210dd620e85c30b7615942e6845b16b22fb47a18233140205344b34333950218b454242ef940a1b6451642eb88862d62172c8c111a202dc454428585863de2031cac3157e18b4508406180c600040304281831e0bb409a42378d02175a10fc29701f1067e255829f01f5062620a85c7082d05de24c900082eb12842bd85d082771cb432d410f895203e2085c21b201d042600a85db1e9903c62da85b908b5028629285a30936174204ec01d202101561cf84df097d013e17885210b6640bc0984039804603c40fb805c806f00dc01c802300aa01ac398872f111e060201cc72f0e6217341c98395013a03f446e81930e662c1c2e4838f027624341788521009e21243b48039157200d409a40398e5e1cc41ca838f0b9204ec486804f10921da42e68393013a03f446e8733160e14841788193007227bc019813480731cbc39885cd013a00e42e48413006e00ac02a806b111e3e2401585cd07260e5407e806b0b760e3c1c0820304d60614067404f8e5e1cc42e68393072a027407e88dd007202140c98037015e1d7402780e6813b00dc02a806b0e621cbc4478017001a005c02a8039006e1cc439787350e6617342e48393071e00ac014841315720fa430e82030bba090c02bc2c30375015601c80370e621cbc2e685c900aa008c015841315720ccc1f4405580aa005c01b80650e621cbc447800c80ab0e4c1c4805504a2217202ac5cd111a00e601b801f0072) (q (ReplayFast.packedGroup 6 0x175c1978603080205642ed85f3041e130427484ff079e23443b48b1f056219a431c863510aa110421d813b105e1eec0af89210b0a160c4a7841f12ad24862e88387032e09343868920963f30fc58285d0963b2c7c58e8b23098213fc26c85d09e7b100c0fa83d907b607340e784f90c8a187479dc2f90d9d2cce1178959166608bc1cf861f0bae182c30181cd04ae08543cd8f75034a0abc30f84bf097a0f3c32686ed05552cce1ec84611df6109a1dac46d07fa0f62197c7bd065e00b42f685e71bfa03fc730432f876a1ef4118861f045e17b42f38b331dfa256421e89cf084a1f2c1d584c30ad612f4274832e96670ed43de822f04622564599801f09ba0f0421c8f37884a3bee29c84be9897137425e4a6188722982599c61f073e175c34983b312f712fc2ac8b3309790ed63de8231073e187c2eb85e7076a17944bd83df15d637d407f8e5892f708bc4ac83d907b61184236847d09f225ec2138c3d187614e42e88b1589ae12fa575c22f14d90ed61cf861f0bae08bc1078959076a0f641ed846109f2108c2138439088614e425f83bd18950ed630f820f15d60ed41fb83f5075e0ecc46884bf0a722c8c2128b1508862d3a625c4d518962c545a74c4b88da187c5c390230e621bc2118c7bd096208c425889d0988f0734308865093a338ac192c0ff1b8908c679b82311e7617b42f9861f037a0c9401689d0864b08bc6258c471df610f453689cf0f0e1f2c0d281a107560c943368f9493a3187c11789d11e0f37cc430c0ff1cad08c679b8f3b0bda08c430f8009005a056478b42318be6187c11781bd0daa3c1c6258c471e2e3bec2ec843d12f6273c4ac8a6d0f0e1f2c21283df091206940d083ab0b1e074c192856b0a2e205430c879b10c2195c40d82309e0f187c117839b02b227447834f3b8bda3cdc30f85e7045e3c54782802d13a13cde2f38f369e731ce43c34f378c3e29d4762ce7101fe383a6d5c0650a2535f628784c098c33fec614c4250a7230a23dec5ef0f7930a625f84c307552bae23083cf15d52f162ed83f907851ef63de8bb19b7603fc7104ba98bce3a1a5c3c3d908fa0f041ec84d509a211b42e84ad189ba12f425f83c109f20fd459147bd89622e1c2f38ba8864b145c173843d045e085c10a8325069a2b4413d87e10f7a108c21283eb0b1e15ac3e14ba98daa08bc21e8ba90f161e1c7fd8f631e8a204c1d383ab0846109410b82150c6e12242c7856b04fe04ec4138805029e15325d4c22f087a06940d08a670f461e6c7fd8f6310360e9c1d584250c7218dc28b856b0cda22343fdc4cd0ff620ba5d2c21717430c141554b978f46295e7fd8f6314ad2e1e2f78b8715262e2e6e880ff1c6d2e1e2f785e716ff376407f8e3e96eb0c0c3674b718bda3ae25b6c5db16d70e7c7d64b478bda17bc7614b338a4a143a597c01f07852c8e2a985590ba12c561c88387032e066c5c34b118a4a12f2585c5ed0bce3b12583c553160b136425f4b038b0612fa57fc5ef0bce3afa57cc4d5097d2bce2f785e71da52bbe75e825b1af92bb626d84bc95d7109c573c53909811ed640487b5061d2b7e25983aa8963040c2588add8202369256cc1011a592a9e0808dc09053187c24a453b820234d2258c9db15aa17b441484b1001208bc30f815915b210f44e787cb075604042628dfe89632a9c11789db15aa12c42f6882912b217cc29d843d15b304046f84ad784ca07bc0e64829954e276c56a84b10be608bc0168ad712b214ee212853b065f08bc4ac842308c2271416786d50c3e273c3c381a1034a074c0e68257042a1e6c40d86370c72195c144848b065e1da409d866910512b5e21e8ad512bb040c25ac1011b5512c627884ed045e12d44ae8df10962187c4e7495d896a13a4117802d12ba0f7225ac43d09e213b411784b51be11d5e3ab87a292bb11844ae4ad59526276a118c6370c6608c43824ad38ea61f42568c34d1eea1f1c40d81a503420e9c31b832505ce09ec2498fa8959f1cf410a4abb87ea0f6255cc3f907b12ade0ea81a0956b00544604aa989320f0a553c5ef11f92a7e0808dbe953b040c6d344b18f9612c41d547b38f021eca54dc3f907b52a4e30f8a749523186430a8303150f149c36748298e0a40fc4144a7994ea3ae251dca3b055529d61cc85db0bad29be008805e94db10f41d38a69939e1f2a533c22f1065298e7a2821494c314e42124a5b84b60852432c0210872107c43284c3096d296621e8a57884611841ec83df0fb9294e0f481b294a30c541554a4d894a03ea524c5350235291e16581ba948b04046d94a418e36193251dc73d146b0c1410b49ef84ca07940e649ed88a60f1a4f5c44313d3037404049e5893a0a74802482b884620ac31b49e3820232624f0c1dd034127760808dfc93b7179c08081031b65275613a81cc93a310f44bd89cf08c21f2c1ec83df074d273e7a287e510260854211863704ae20aa4e6c3470e1927160e881cf04ae074c4e1c21513833e040d049b5842a18dc12b86570ca11da6328864d04ae1c3c10a86a50ed21e82486c78b0f46243225ac4e9005a0f7423084b512b2109a4cac43d12ff3d64211497b845e10f44aec9590845256e3e588130c7125663f087eb1eea246e39e890d8342242e10a81d304ae073224ac3990929242630f839b1f3d23f608188d98202369a32cc6590456) (ReplayFast.packedGroup 6 0x6b415987a31ec63182159c39f0c3e3e7c20e8215043208a41828acf05560ab415b8b3306c21cbc15989ef072e2d3c2e285cf032e066c1534b4781f6029a153c455015106b659c843d0c3e06b44158229054d06b60fc839f015a187c7cf85d7035e1a4c10c830505560ab40d682b71666073438e82e0967302b40fc88171d7e27bc61e8c3b167209cc567839703ce0b540e74b3983f2205c0568ebf073e187c2eb81cd03520a9a0d7c5e7035d2b9e37682ac94f303fc6e841af8bde06ba258c43d18510ef65738424835f095c30f81f9073e02b42eb8a79045208cc1538019035e073468442a7815a07e41cf861f0bae17b41de8b0b18aa31444f781cd03ce06b415343bd815a205c10782c30c3e0e7c20e81b30962120423682ab159e0aa418d800d05ea01c41de89ef03d2401407d864f0e5e404c1cb80a9163b171422a43bd877a2bfa258c65109620f621dec43d18363074230846d084620bc3f084c3077929e605682c303f2205c05682570c3e2e8410b882b087a3afc61d89ef039a079c61e82a7854e2b3c1cb482b8f36206c3d18f631055205e056839f0c3e178c2eb4259830a03620fec33f051a0e5a0fcc5ef03f2096453c8b39015a177430f81fd03d62ad45a341fd815a177430f841d041e205c56b8a6b03fa242240bc5dd168e3af440b8b1c967307e42f38ec496671bdc379857d08812c7e1198214963b10f45cb821495d72d345a5839695ab2f645ea839694f302b42f183991f5907e62f681f893b700647a8494f898a19d20fcc5ef03f11a96251900483fb09cc00e81b9036e0adc0fe41f993b602b42ee861f15aa1a9453c81f89103110c21e8d0283f302b42ee861f083a083c4a781f915ae07ac5358273039e06e40db82f303fb0cfc80783970b8a173c0cb819b08aa029400585d683f302b42ee8c17182a3e3c0fe81f9159e0e5c18d836105591ef627381168d4b276c05685dd0c3e29e405689db1212177430f82590f7a305c60a86a50bae22047c781f9159e07f41cb871d06361bcc15582c5111d2b3e15e8a508f7b02b43de89da956b0e6c2eb4a79800a175a534cfa50a9920f601085e3107928d62318422936b12741ec494f8f7a02b2484c1eb039920f60dd82ab045228d235ec2c5055112c614e866284b3095c05685ed0bce096425881cd03d6276c78a44b184b217bc2f684b11d851a9621e8a78896302b42f685ef1616187c53a8eb9003a10f42ee8c171c72151421283eb0986131476382cd03723de415582a903fa07e480943eb8fc20ef63e38f488647129410f42598bce095c0568259077a07340f281eb13b6365430f848107d5097600c8f4a84b3179c12b80ad04b2097425883bd039a07440f281e703d207ac16789db1e0a31a46358c671982187c484843d1e620c8c211846107d70f643318650864710f430f85e70fc61f8441e87c710361f747a483df07d60f641ed846d09d24014327870f0e3a1a941cb86670d7a0c8c7d48632877b02b43de83bc902f08a411981b70032341a3dec5dd08751ede1198080896302b42f1843b87363eb21dec5e70bde205c76943b3959e1faa0afc40b156902b60af87bd015a00b41d940ad815a057c1d9c5ed04610cbe07f8e268463389c0edc0ff1b8102b63de8231073e187c0af83b302b20ed405684c3077a10f41d58b970f961f940ed84230982118427c88d107b2311c12b8219060a1bd42c1832f070e1c321dec3b50c3e29d45fb8bf909b2134c19740ad8d261ef411883b3073e187c0ac8f3d076a2b5c53a85e702be107425f84bd0a72154c27484f908aa0ef421e8425172e1f8c3f0883d0f8e206c1d383ab07be0f6424080fb087608a411984b1032e2ce4054c0ad000602a2258c82f171e03fc5dc443b8f7a187c0af84b1042e085431c830504ae1be437981d10e1e408c16786a5180a1af43db43bd97ee2fe441743b38bce08c41cf861f0bae057c1d98e970bca137c21e8c01180612fc417853908da10941ec87e107be1f1c3ee43b38bce3004601843b129e0edc1de83b3170d253e2f38c01180620be25f84bd09f22c8a21dc46d15750cbe59185d109fe13020afc231073e1ef430f85d7065e176c0af8029005a187c34985ed0876130c4a787688877187c117841d097a12fc29c85590a1e171c2428769087a10943f087eb10361cf44da415f84621ef4197815f073e187c0ac8693105e10ec30f84b90a46143c2da871b12f71bdc378833d0e1910ee21d84c0929f08bc21e8a69075510ee34985ed087608bc4ac8539084a109c21e846109a60e7c30f85d70bb630dc61a81591646197432889c51e7624860e1861c905f17b41178959073e187c2eb85db097e14e4212843d0ed3394c07f8df088770e7c30f85d70bb608bc1ef860b0c062bac0e68c35186e095c10a879b1eea25ec26c84d308761304050864d0e36143a21dcc37186a187c591849b0c9a1bb4405415f8d261ef4118832f073e187c0ac822f12b22ccc0ed815f07b20f6c27c89c51e7610ec0e981a10f0e3d1410b83050dea0aac2c1844186861c3221dc1cd083f191430e415f84621ef4117832f073e187c2eb815912b21a4c79e8b3303b60ed456b83df0c162bac0e681cf04ae0b3c10a879b1eea206c197840104620e7c30f85d70bb6057c58e41db8a7212e4213846107b9057e11781a103b60694118839f0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x284a279c22f185d0ebe08985cd0b860ebc22a44ef9fda203a276c7350e661cc456489d70bfa2b32089c5d31afa044a115c393071e009c43141138ba614641158389072609342f185dd0352172408985cd0b763bec20887ab0a0e13cc2328bac845708ac2e98efb10821e6408987ab09d717b4618422b8ba63bec08987ab09e608ac08987ab09d63dac62a44eb8b761724089822b0f56141c28c85c30bb617642ee8c3709ce31645fe84c5045e287a115c5d30e6a1cbc327822b0a32044c39a85cd0b92170c3d584eb09de13b4117862d1812178c2f085dd0822139c7be875b208e2a8a277c4eb0b76172408987ab0a0e08ac28c87350b9a170c119822f0c5a18c455e85ed16aa302422685e10bba104462184e71efa31d41f28aa089d716ec2e481130ba61eac28382570456146439a872f0c9a11ec23085af09da13bc2758b83042a1e743aa80bf0a3a1c5c042451d8226174c39987310e5e18ac38b8a39018210a4378851d0df631ec2fa85d90eb51c5e28c83570e2e219c3c0810302f916be39785d30e6a19343988a27145618ac50784290de2289436b85ed190108ae398822b022617242dd87ab0a0e13cc514422b841e044c2e987350e661cc439785cd0b92170c2f488270bc617842ee8c3d0822139c6278aa50c9e08ac5748ae507c20f9c1f48f4d027607a40de883113be297c2d748278ba61cd4397864f0ba6083c7a6822f050617b4604469d845e302228cc1130ba61cd439885cd0b923bec3cc8c4d18561464413869d146608bc5ff85e30bba30e4635841107ca2aca413c3930712209c126469d8a32044c2e98efb189a1cbc39a864d08f62de43cc8c2b0c9e095c230869d045e2ffc413c5dd0bd231aa34ec0370e661cc410a8a370f3a1d5405f80bd0bda17d41ab85990516125c413813a8a33044c2e98efb0f3230ac62687330b9a17241c983890a32318c63685f30bbe1784126841118722ffc50483e5045e18ac34e89308a33044c2e98efb189a1bec63885190bda31ba504c7991856313439a85cd0b92318c63685f30bbe17842088c3917fe0f941178a0898cb01bc1128435060a14e43714c6398d617646364b61902618da3b5c0850c5600da28cc1130e760a0c28c8ed282274094631842d0ba61dac2ea85c90b760e241c08b61015e3d2c190847506e63d3463282ab055a143c0e4811309793d2e2e98d7d9df61e62631c5d318c640942e485bb086a01b403784c108ea0dcc7a8850e98c740942e987350b9a318c3cc8d7d16c202bc7a88ff08eaf08643ab80be98cb1cd439782831e9a193a5b0d02518ca409423d80ff16c135f663185bb204a10a42e48d7c98cb11ec5ae4977931225dc09388e898c7174c77d4c6180de0892622c06f044d2fd6034844d08652f4612680a2941717a45054a9984ae3e2254bc43d0e6a1cc454b862d1531282e2f58f4b1ed51a762fe8a0a8bf317e45b585f90c3e1cc439785c30b761a722fcc5f90be617ac7d0828318492cee01683da87e3090c1f844918be61e7c2484b0187260e3c1c483811fae08bc6194af595ea2fd41198b3a95eb08bc11c8b409513004c7c3479f87260e3c3cf488b98ca10f4622479f87b2009c82045f987be1b542fb808516021b5c3cf85f9111528c62e685c31ff20efc00d845a91171cd439985cd0b8616ec57a8ac70abe116c22a801b09ba3fe23cfcb010df617dc04286d907be1cd439984390c6217e45448a3111161e7c1e1488b8e661cd444583930712175c10e824d205a3182199c33317a12c062fb87350e661cc42fc8b0098c3318c21e8c408b1b318439a872f042a16342134fa988c2194a7d2c4e51ff11cfe013873e9f4331dc2f38c809f131cc439786f10de614e41828f8a9f0f07a40db4f778fb230dc2f88c1297371f1c3cd4a8f98ea17bc79f8c1c9517170c2dd84b90abd279e5cd8bc093970abc154469d8ac21bc21d9c3b308451a464e58691082e1a723bac0270ee9272e39a87330e62279c20b86d715162a3c2fe89ca93cf1cc43428f710bfa279c36c89c89ee31ccc3988afb0db22a0a7b7c5e70bd630c479f8c20956310e44bf4aaf8e621cbc5388ab10db22aba7b5c5e70bd2316a7a8c2831e9b1cd43978393070209e423d864c9e970a0c60b4f438f3221042f48c2c9e8340dc1d34efb8e6a1cbc23a864c8f431d9c3d04ed385063062763c4c5096d3af601383da9d2f009c0c04d0780ce088a4e0c9c1042d31a67b18424901b40fc4064c6791061dda5d6c1011759318620b821698a710a42af4c4f98d613146394863805a080a413c82710c61c5a623c1e9165130fe18286f2965300940e64b1b987e2ca40eb8b1a987f07540ee8c1c98770e6c0064c3581821b5c2124c2985f21b42602c1670682046a5ecc58517570cec0b34b978af215925c7c02107852e1e1a28250969f0e5c16a81f3039d2d3601681d0967314ac29183d694db0a4407e49cf8baa0032415c7e50845205e5d68bab072d15ae2618efa897710940a3808285670b0c15541f9898612f206fc1f9073e02b430f80df035f17742eb40df81be007405640df8bce037a0d6c4c30975037e2f78b39087a187c0d785ed035a08cc10a8a6d139e2e5c3d1879b10561f2c5858c4f18a61d447b1881b075609d43db8423084a18dc28b856b1b06037c145858f032204ea0d6cb39087a02b40fc8817035e) (ReplayFast.packedGroup 6 0x104015820f204e031c39a872f0995010602b804904523d4c06387350e661cbc50581570046010412b80cd042a234430f879d0f1e08ac60b8c550c2e074c0e085ef059e268a115c22b0a3a08a410a879b10361e8c3fa85c9071e3eec10783890726093400080c70e6a1ccc39885cd0c2e18540d384130d1217c46128c1f0df618e408d83cb09ba219460c422b845208543d180010766105c21c8f63084e031c62a8c5f087a150c7bb8c4d09ba0f1a020c157004617241c78fbb018e282c02b820f07120e4c024824d00021cd439985cd0456105c60b8c550c2e18540d384130bde316c02087aa882f031c39a87330a3a18541ef85f1082d14762f88c1c882f083c1c48393049a031c39a87330e5e17342e48c1d0c2e18540d384130bda3084357883d09d21e743ea83cc84571cd43978fa882af015c10786be80af083c1c48393009209341148f53018e17342e4802d004a00a45358a0b18aa10645bd846306e6095c1d98439087a2e3c61e40498002031c02b8049005a08ac0ab81b68457031c024802d1416015c20b87350e662504102c61702af07141b9404980ae105c10780c70e6a1ccc3978393071e0e0413c815709d2147402486171282282c81582e10d3a1d941e886528093031c39a873307260e3c10180490409055e28e8057082e031c39a87330456282c0ab8a171281012602486148457083c1c9838104f21cd439780270456055c32983d51fc6119228ec20f00ae0e4c1c082790002031c39a872f071e06dc28e820f00ae1afe1c983810cb309e41b94057882e000406380290056008c505805702af031c39a873307260e3c0ab8940882f031c0008057082d1476013820b09971de43294417841e031c39a87330996147420b8b65005a409c013822b17e22c6430b825b180607644dd451d818e1cd43998393071e00a401580231416080c30b8c028997031c39a873307260e3c26580290056008c50582030c2e30742f88c548997083c06387350e6617342e485bb07260e3c1c08417005a409c013822b1f76061c07d8617163623c44af88af137602c408f8b5c882f083c06387350e661cbc1c9838114160dcc13c81c50392185c3588c55082b17b463a43bb818e10ea1d7c22f13890cce1cd80c71f690c9e542813f12ad044e1c483810641031e0898f530e2e0c9c03381130ba617342e183331f9a006412180c704490cce2e987350e5e0c9c3cc864d0e660ebc199800107aa031c35783ba86671c5c00b871706660c9a1ddc415064d031e38b832700ce1e642e987350e5e193c32685d5043614743af80c6875f174c39a872f064e3cfc3cc864d02261ccc2e685c307260e3c1c08455075e176c10283bb07aa1abc17084170eca1dca20bca8f064d0eee19385cd0226170c22a83bb0e2e0cce03389ce864f174c39a872f0c9e095c3268461022617342e1875b1f120c9c21c84551f9a0ebc1d984230bb61e0458087eb12821cf410c8305082e1a142fb8aae864f1d6c2e9872f0e6a1934230864f04ae3e2419383330766108c58087eb0e7a08643c0882686670c9c3ad85d30e5e1cd432684610c9e095c7c4811306662c0444582150f461e045f68f63084e15147d38c7086671d6c2e987350e5e193c12b864d08c2044c1a884cb0bbe0cca2c8c393071e003c814820d091d132e26585db0e5e174c39a864d08c2193c12b875b06a2044c19944cb8e5e174c39a864d08c2193c12b875b06a20e241c98327049a1ccc3988bb917c22f7411786fb14110d462a4830d1f150c9e3ad85d30e5e1cd432684610c9e095c7c485e30bc217743c083270226174c39787350c9a118432782570eb63e2444587810e661cc421e876b187a132c1a8850795f617d457b43518226152419943278ba61cbc39a864d08c2193c12b8f890e661c941d98423018208a43f087eb10361cf410c832706a2209c5868c7718fa196403185910d8221a43fc86bf0a0e2b1a413c305082e0dd23c0c1130b8616ec2b2475b8f02044c2e685c30b760e241c0875b178230cc2b283210a921a141ba8455075e176c55785f718590dd639880c115861b641ba478182261cd439885c30b760e4c1c48381087a1dac61385e30bbe0934617875b18661bec2b283211782152457b862f05dd1c5e2e9872f0e6a1934230864f04ae1c5c7c4875b93fa279a38bc75b0b8616ec08985650b9a116c50787810e2e018a3c0c9df0eb61e04413471793be17742f085e3022617342e1845b0eb603042dd85650e6a1ccc398871714271b5c56485f51599283e4ef85dd0bc2178c2e185bb022615942e6845b0ba61cd4397864f071206a4085900f0f021a4438b47819e7e17743c08c7693bf1d6c2e185bb022615941c481670b9a116c2e987350e5e193c1c9838f0702095403189df1fae2fb45ac8827047209c448f81870282259a4efc3890726095406087310a921b5c5dc8a1504722cda031c7350e62018a3adc72f0ba61cd4326846103be1d6c21385e30bb6110c4ef8b50941328cc2fa8a3693bf174c39a872f0c9e095c3f5873d0bd62cf479f8af5042a2d02431c81b0fc1209e2e987350e5e193c12b864d08c230cc5ac823307651e062f58c248eb70e4c1c783890702110c21e8b448e2f1cc46398c3d17ba1bec21e8549158516be21e89308a3b019c05345198342108c7b1878a8a0f1ccc3988acd0c5a)) (q (ReplayFast.packedGroup 6 0x31c2fc80490b861b542dd855f1ea617341c9838f0036003c00c80850b22115410685430dae05c427641df808200320abc7350e661cc428340578082019c61d803e8093170c36a85bb0abe01242e685c308b600dc7a98057185a2d44221806306ea042c2ba40578b9a170c22d8f530e6a1ccc2f5805716823cfc59e40578886055a024c5cd0b86116c7a987350e661cc41c9838f07120e042a18c6b15d6110c50980c0806f3d4c01b80490a8617ac2f38057006e179c7a980490a9200fc7ab8be882e310f461c40498daa170c2dd85650091055e56085f5157d03261418c42810b1cd43998393071e40a40078019155a2aac10685fd0d6501260428037041e1b541c4838106420122042c0370e661cbc04285f515f9015e60c828318dd012634285f51ee100de7a9803f0082031c01b846107ba13a40ab8171019210e42218b5100360f1c26184dd18d6012425b87f11e8a215c02b40c982ae3d4c21287eb0e7a1f9c3b38157019105c60ab8041007e00dc23083d907be3d4c7b48c3c82af3d4c2a48bdc819b1a5456640378b623d4c3f387eb0ece1cf401b8c6b0a86032602480578dc6085c37d8941205a31ca024c30d17b900de3f5873d0fc2204401f87330e623d5c63a8057108e012463986fb006e1a5456d40579ea61cd439987310b9a170c22a8c3d087a030434a8acd158e1b643168216809300fc7ab8c75018e1ccc398884718e61bec01b86950d3e2bc433783cf098628c201fc049007e1e647a985c30b761d142b2805704ae17c406440cb861a0862064c7311082317c5e6830d0a922a1410c86850f4618ac63440578e6a1cbc7d48057007e01242f88c5e80af3d4c01f8049019a170c2dd85650f321d1439885f1179a0c342a48a850d0a18b43158fbe80931cec01fc7991ea61cd439785cd0b760e4c1c78389070201242308485007e187c821864f1532304201fc03f02e21ccc39a80c702ae185c0e985cd0b760124242846100823d4c6128a6b0fb230340c682eb0a3100fe0b880c702ae17342dd8049090a1e64020839307121b5401f8a6b0fb209340c685cd0b86116c36a8f530e6216ec1c483810642159442e839503be0bba01fc0c70e6a1ccc0ab86150c2e17342dd8049090a1e640208f530b920e4c1c783890702304402b81ff08260e640c68021001a094406480cb007d05c606387350e66055c30a86170b9a16ec02484850f3201047a985c907260e3c1c4838102e230441088057003201940ff901a82e31e640638a6b0fb2063457a4157941630745058c5505061052024ca0b009230740ab820502e2282c3cc8c2d1ea617342e485c307260e2422a8411187a10f450683b3152a094412b83e91eda0dca0b8c20502ae282c3cc8c2d00823d4c39a87310b9a170c1c9838902e2093450e8a1b0c5628341d9845b04ae06341b94205941631547a987350e5e118c329827516f505c60ab80c7141631543cc8c2d00823d4c1c98389004208147c38c4704a2095c0c68b7b17ba118c0b842058042031c5058c550f3230b40208f530b9a17242e18419078610e422d818d16f60dcc231817984ae0eca0abc0c7141631543cc8c2d00823d4c114894104662d4400c8f8702ae06345bd837317ba118c12b817186a2234430f8c7682af17342e4841914163d4c2e18455187a0fa454b40498f3201047a980c70e6a1ccc2e685c907260e3c1c483810c2e18540248c1100ae07fc2098171042206340ab417180920e041c987990cb201247a9817108862cf43998735018e185c1c0838f07120e4c3cc8c1100ae07fc2e686150b92104c020818c82e3012439a8381071e0e241c9879918221cbc3a08f53042a1e8c7b1842511a2187c61285491779055e1c083930f32196202bc0c70e6a1ccc30a83df0c2e074c1c9838f17e2080c117840b0b5e304a024c0c70e6a1ccc30b87990e5e29ac329825704ea070c358804909d62102024c0490d3a08bc2f68bfc80931e641c48393049a3d4c02487350e620ecc50d862b143901267a98041138a2ff42318b648083031c39a873307260e3c1c483810082015c02487991416304461680290409012602b804107260e3c1c48381005a3044024902b07aa055a024c057005a00ac5b485cd0726009c07d85bb0702061c06387350e660e3c1708c2100920f541e986150f3e30742fc8491091e13dc34c86008093015c016838f07020b8402083890726304406387350e6605c430b804907a2055a0b8c02d071e00ac01380c70e6a1cbc1c9820b0ef205c202bc0c70e6a1ccc39780570c2e18540bc802b07a205c60b8865282f30104066c5f11081015e0208f430b9a0e4c013802b01f6015c1e883d30bd603320abc62311a103361c78381037a40ac17085bb030e1ccc1c9838916f6205c63a865b05a205e43c986970ed9015e0de805720560f541c9802b0012031c39a872f0702175c329862304f1015e1c9838f037a009c10585cd005603ec0208009018e0e04170805707aa03342fc8491091e13dc2eb81570c4630c20abc5bb0702061c39982d10d3218045ae40cd951e30b202bc393071e06f4013820b005616ec1c081870082002406380571f6a30b202bc38f070206f417080c70bf211943b284f717662cb409581d912c1012660e8765184101060248041004e083c02b83890726093400080c7071e03341058f8e819b) (ReplayFast.packedGroup 6 0x73a06bc2c30139035606a800701ad2566201802707b125061548253866e0ab2127c24f070a094a288c38b07060bcc12881b287e70a2c24b813a81d30bc4290813307e603a2286c5110b6e14322c3c399073a161c22a493f85ea0a3c0e1820a830f061c7dc82ac830f0d8c34881870b421302478c1d1039e0aa4156835b051e0bec160821091a314ac29183da915f00b42b385650b3a222e27f83dc90cb10d42348473072621762bf8562908f091c124821090830a4405347ef8fde0ea241ec3dd0ca2194c30f8490905f198c4da9004905700a44ea48278c4211ec219481783d2004c01285dd121206e4544880d839e0d8417981fc8b5b178c0dc436b86d616b40c347f58afa1c2a0d5c001035607323f8c23d048207ac2ee821b1212072c000835903720bcc10843f184860fc23eec49d0c8a088c11e900487e3088c11283b307e10d1e2c383468fb3090c22f47bb8b3e1bb439147ab8c520d841ac8c44868f0d1c385833d0449152e3e088050a951e7e2d483650e451e66326876d8caa1dae14990048d77166c35d43f18032090c1f8876b0eda06ea3c9c8110fc11e0637d86748ef32034382476d866e1db23bbc62304451dce314868504460d6c3b6c28f04211d4e3a988228ed7090c00c83f105f606ea3b2c4c1097e148c2874749802607a43a4475f805209d40e8475b8b0208aa1f4c2cb07d11d260db833f03711d160f581b70002073a3a0c02d07b91176037843288b311742e084588e77004c52947358a4e1b4a399c3e7074d1a7e035826b0052188c34f80888e631574260472f844e0ce4111472584c20a7414c8717839a001c111471384da088a361c1f516511afe31186548d7714940ba469d805a1a7218bc31704491a760e6869d044d1ace22583f704551a7e0e6869d84460d6434cc2f50cb51a5e113865b04451a461b185a7030d1a163148c608cb70a5419c82108cb307ac30d45f5805217d231ac3cf0909184e0cd8199004a004c0f480588c03066c0ca85f48bf300740cb81991f8117d613580ce8ba3005c08b45cd887202922e4c01f022d170e0cb8199022d16ee1368227000e07422d8c5230b5f168c11545918e321aba2c6c64f0caa27940e645758aba10d22afc43d084514761ae85a10309146614b86ba8a0f1aac79d44f78a4e1b42279c61f02b113b619f84eb86720aaa265c3030c2512462d28464891f035c2d38363030911961b286ad0e450d1e1a3870a882f0a7c07e441582b21c321f4c161002e04521e5c3430bae187c38543bb8aba12fa1d9c06704460d6c11243978b8216fc2da8007000200a40168509072a0e4c2bf8585097d0e562bd8581097d0e4e05580a5052e03ea1c7c5bf02c6136408e811705fa3eea1c4c62100d2113c219438183e60b640e74037806e2d3a0fec03703f90dd601b8ad086e700dc4174333806e2c8a0bac03702e9028601b80a085df00dc7fa42eb806e402a168c0370d850a0e01b9012845700dc2e84211806e0e5a102c03d02b9077e31a8633045210e46324179864e26ba063c141127d00de01b839d018e05c631085d682af3ce40d241139ff620e2066c2af0ce9021633a9035107500fe56283a8806f021401b803f1769032622d801b08a903062308178810f16641ab8712810b00fc01b80ff17d900fe1dd803e80c702cc05883b280b703b402d4057847218e2024c7bb02b501060ae80e7007b1d0c3bb4037807e00dc06387350e66185430b840307260e3c01e82031e7e3d4c031843d008200f42e685c3007e00dc04384550daa1cc42dd83930712093402b8a15010a08bc34e8f570abe01245ff408580c6015c7a9843d008217342e1803f006e021c22a86d50e6216ec6188f570abe0124615406380821ccc39a80c7006e185c1c98615007e100c1c7803d0406021c06440418e661cd406380370c2e0e4c30a803f08060e3c01e820303a6021c7a9804100c62fe479f8c27045e06843c389591e8a1632031c733006e00fc2e685c3010e11547a98731087a0304066803f006e1ccc39a80c70c2e0e4c30a8403071e00f41018f3f00af00dc01e87330e6a031c30b83930c2a00fc201838f04063d4c21e86fb00ae17342e1808708aa030436b83df0daa01043988389049a018c34384c315160e941ee87cb08c220aa02bc0c70e6a1ccc30a83df0c2e074c60389311e7e13ca01ec03714d640b401e8057010a1bec2f78c1e810b17342e1803f006e021c22a8f53087a030439987310199015e01b803f010e17bc609403da05a00dc53585cd0b8600fc0438455018e1cd439986150806185c36a8f530e6217242dd803d188631047ab86fb0abe139c61c854315862bdc57d8ae30c5e19ac51688c7149d00f67a980370be600fc04380c70e6a1ccc30a861703a60f7c2e685c308aa40b421e803d0b9a170c01f8037010e115406387350e66185420186d51ea61cc42dd8b2d16563d5c37d855f164a01262a18ac2807b10f43ee87c90f961d243f2803d007630d439a87330e622b2456682f10a42125c145818f0276220c4254037806e00fc0248f571ede00dc6168333007d0126024801700ae00dc616803f0736012403381de80af021406385f90092170c36a85bb0abe00dc7a9803f0e661cc439785cd00ae30ac2a181130d221a1455781570df618ac3168c2f06ea11541fd83ad0d1640f41778a2e810b))) (q (q (ReplayFast.packedGroup 6 0x21a0a6c1991202065c49c81951316062c332867f0cf229f419385730a361de20a3c0e5110a06544c580c7032e0e1c2e785c507221cb43938729161e2a0426783270dca1054802413381ca063c0a18147033224040cb8939033623340ca898b018e172c1c6818b070e17141c883771ffa252c40c9049026640fc3ca8a7102f22724019828114fa053438686d3064e17cc30681e31502067424b862d01d62814039825482f303940c78143028e066c46680c7158205e424b8a80831f22140ca898b032e0d5c1a984cf027e29520a1c19701ca24e40ca898b070e171419683351496050c1934179833224040cb8939033623340ca898b0b96062c1bb8ffd209240fc0998a710996053453e85730a361f0c0b681308267412428f8132829b199433b83270aee1c120a3c19b119a0a1c14589c915822a020a1c6790e1904fe2e585bd071a0dfc35486d115423cea09ac6270de904ce01a813481cb050c072412b80660a1c4e78134824f1b940ac40e5832a065c0a48916818f16f40cb83870b8a0dfc36a870b02f21c8c0a686a90d4e031c072830d11da049c09f832710e22544497812b0265049e0ca85c5070e1b54385887b135e25f44d4812702672e6437d82a50c462ebc33e85d681cb06540cc85c5070e1b54385819b0316065c2e78391131623345428939120229fc52a87290aee0cd409585150b2a0b8c1a986fb175e1b1c8028a810516125c3e140c78daa16f41bf87230d2617141c3870b032a062c0cc853d0a8e15040a38307018e1ca40728141061625dc4c48515101e200427a40e58e5206540cd818b032e244444e892d126e048c17183530a2a13d44018f9d0e021dbc3ff87c101ca04ca0a3c195032e051a0a6c1790b8a0e1c36a870b032a065c0c78193028f05340a386db1231064e36a85bd06fe1c8c349819b032e0dc416981930616050444e8497091a24ec320893483270c1c29082f10b8a0e1c36a870b018e1ca42a0853d0336062c0cb85cf072213bc40a85f3109a40140c986fd0f860dbc0a0889d051624ea1b7c19b032a229c145898c85a717141c386d50e16031c18385bd06fe1c8c349836f05a50dc60ca8197131e050449e40c7832a065c063436f8336065c185814106aa227449284970c8624ea185c19b032a229c24b848d131a19044c34307832a065c0cc88e3028223a2169c36f06e2150429e818b0a42205442682d2831f1b542de837f02f21c8c34985c5070e1c2c0cd81950316173c1c88199031e40143d6830713162334542890115062a04394833505e2148414586ff0ede1fe40b58130860f066c0ca818b060e0c2c476813f135a26bc455872b13551eb60cd818b032e066449c895712aa228c4738953060e0c2c395c72905e2148414587f90dff213c169c6fb0325063e36a85bd06fe05e439186930b8a0e1c3858195032e17cc561830706161bfc0c78955027e26b20c7c8ed0d26066c0c581970e560bc4290818f1086212c42787ad11061fe456284ef159204fc2cb859502da228c4a6895105a609f432586ad12452b260cd819511560fcc13e89ab0c8625ca562c19b032a2b1409f88ab07e612344d5864113492b160cd819711460fcc24689530c82253237fc5c5070e1b543858195032e2b1437f8956958f188c0ac4ac5827e15dc4d748ed832a065c0cc88ed027e239a277c72b05e21484277818e9587066c0ca818b032e06644c588cd150a24e44808a830e5215dc1788521031e212c426888307e62a043208a7b0b2e123440a4ac18b9e0e44307900482f306540cb84cf0b8a0e1c36a870b02f22b040ca898b032e04f449c4179832a065c36e86d902f12b060ca81970dae031e0638990957f066c0cb83870722093412a8067003602924d1cbcf08862cd238ac67b0da5158616f82a905be187c38c89a30d623ec417f8ac1157e1bc418d859b15861c5433e85d7073a00241cf856103a2171413282109587166c17f8527039e072c000802d04ca142410884b90b852b0630f871905be2afc18d89a30d6219e438a81cb04ca08442e284408e2b0b7c38c86b11f62149c369861f157e0c6c4d1875f0c121c540f785d70c9a0844803839d0736173c2424abf85be0ab24d1c31513460d0c1524abd8de60ab4155836510492ace1c88387032e066c5e84aaf86260aaa556c22d03412aae13581cc954b188c3284aa38afe059a550c4f30e451176314845c95330bfc33f86d2852f0a5c07e4a978c4609c41134a9587ba1aec1ec4a8f87b6126c1ee47d38fa60f32546c435093210da545c2bd055529ae00a83c094a715ec22d4a4f8466110c4ef4a3987f63af2519c4c3023927b600d89ec93b318944bd469986b206ec34c89d88b6312641ca84c10b6212fa518c5570a0608ac59c84bc945f188421b42b587320ad2516c31b05ba0ab2515c00f1e9d28a601580d08f670d3c18887b302fd289e1fc85db0c3128960cd8197070e173c2e2839108aa02a450e824c943f08e40d04a1d8336065c00c80a494371c643264a1784da19423f7c4c50fde3b1a509c19b032a3dea507c47b01a928360cd8195005611dc0684a0b83aa24c2504cbc907ce2c5a4fec0170149279e58981d517192796363868893bf3d9421249d582b605f47ec8770939f2a344a549c589860abc08c49bb8d6218ec30a49b587da0f9459049a3862a1bca4afc2fb05e6) (ReplayFast.packedGroup 6 0x1ebc09181250622230c46986d50dba1b6c232870b11b904ce0668197009e031c0a9820f0092066447f890511ca0d3c2b781330652056c18887af0ee104ce1c385c503321b5436d870b120d04c60e9819b033200cc58b861300b22eec013812b8be22f22074c0cd032e013c063815300922c240cd818b070e17140cc819d01d21c345ef813517d61bec31c8a771292235c4838a151042208c1a78329157e3fec3c68bc3074e068428f82ed025503a60ce80cd009e031c0a980e9026a2fac0988bc3157e284450a86db140104c602780e9026a2fac06680c7179e054c09881330c721f7c36b86d914e504ce02780c7179e054c07481310c6e195c09a85bd06fe1c8c099878b1ff60e9c1ef813f0bee2f6a09fc5d90d8e1852099c1a103a604cc5ed89e103ae2c5c5dd826d165104ce2ec86c70c2d04c60cd81991042208c7fd878d1e920e9c0d081a509860f7c0e982af00c21a3c58b85d907da2f6a074c197009e031c5e78153070e17140cc86f90e1618e441088231ff61e340748bc31e9227140d240e98c4e1252066c5c5018e173c22a80cd0bbe0e647da40cd832e173c2e280c708b6115400d819b00ce028c114804f02a60e1c0cc870d17be04d45f586fb0c72207c40e85c30986033408a40e59412282a063c629188a2164027847504da021e5e485f11775012602780e5010e012409880c70dca04cc07488590c963112074c39d0dca17141c3870d0336065c5df80e9027e08a41178233176e2cd40348019014504fe2e58719071a1b441ce8f9f17b6066c0ca838707222edc12688a512da17ec2fe8965027e2cd403b849512622f0a099c04f009204c40638133177e054c37285c5070e1c340a68229044a002c0338f9f166a08e45db4153979e066c0cb8439134610f405488c5157e2f0a0a6c04f009204c438c8be5018e04cc5df86e5029a019c113826d0bde2eea0a6c6e50b8a0e1c38681950b9e0e4422d887712ce3e7c12a41338b8a0e1c386820f02a604cc4d1814c826717141c3870d179e1c645f2820f072204cc12681550872287400380de82ab1b940ca85cf1f3e161c43b41338b8a0e1c38686e50336065c2e781330151054e114822f04662edc59a85e113b505360ca83870b9e17141c8845b04a2259a0a3cc6702b504fe2e5819b032e173c034808b086e11d42084133892a1152063c0c7009104c63f48049832a013c5f580490df62f7c043862d0c560e1c2e785c5072204c409f898b10ea26144b189710dae04cc4c9413f832a0e1c2e785c507221b6c36c887b133a25ac4b989b10267192432585d70bbe178422a8859049904c60ca804f17d6012437d8bdf010e18b4315819b070e173c2e2839104ae04cc36d86d910f622ac4ce896b1362049c09889a48267095c0ca804f17d6012437d8bdf010e18b4315819b070e173c2e28391131621d4453898512c61b5c0938993130e04c632385d70bbe178422a8c45049901260ca804f17d617141c3870b010e039458485bd071a0e441bf89af132215bc36e832913721c8c0988049069a0d2c184897513022efc32586ad0982216456a8543179d01260ca819b115a0a2c0c5804906ed04c60cc819511de21fc17182f1130204fc4db412784ae066c0ca84610261021e027819503360e1c2e280870e162fac0938133135e264445686dd1372190c3208147026225d2099c3910b9e06542e28387010e1c2c0278beb024e401437d8bdf029a262c43a86d70266264a0a6c1950db61b6443d89b1026718ec0ac4127931a26ac36d89b2810f1fa40998195032e0e1c2e281990c3e049c0a3887d1366021c3864147832a173c1c890050c8221e407489a68287108c7c987e08267013c09387e908c2066c0ca85cf072204cc802864301aa2d7c0a188ad016a25d20a1c19b032a0e1c2e2870d028602d443580e8828721cc2794133832a26cc37281328263035409841338b8a0e1c0ca89b30e1a21f40cc8197010d049e37c80c681cb065c0ca80e5024e2462098c0b516bd049e2e283870e16187c3868197032a21bc0cc8087810e08dc08c40e5832a065c48b8911009e1be436d8beb018f187c37a40878d060f2a027c087029e013a043c04f032a065c04381451221021e0a5804f832a065c072898b009e2a04043835706aa133c3218a3c810f065c0728939032a262c44285cf0722013c540900501d20c9c19a8577033224040438a830a420bc40a3819b119a031c0c58127099e1664360886710d220543fc848d04fa29ec3228a3c824f066c46681951316062c3218641147a29ec13e8597091a1f0a074c3870b8a1c2c279870c809f06640728901010e2a0c29082f1028e22140cb8939033623340ca898b03160e1c2e283910516125c02783270e161c340748131065a0cc40a98a4b140a211434180331392069c7e8824c81d322140cc8901033623340ca898b032e0d5c0b7816b06aa0d4c26780e9147a29540938031006624fc4e441318266125c14587c306ee055440c904901ce05a40984133851604ca027c28b0a420bc419a804f026705cc0b68377209204c2027c3350aee125c145852105e21f0c0b5804e810f051c0728885033224040cb8939033623340ca898b018e172c1c6818b070e17140a1813305da0b8c17489c914aa292c560813f1502133c24b8599029a1c3436784cb064e1a4c53885770a3e)) (q (ReplayFast.packedGroup 6 0x1a42e984750a060f5c2198389086e12845184309970a0bc2176c2ed16b603fc5af42ed8ba601a417182ed06110c2e16b82a88613174c03482e3044e1a14152826f048a0ba2169c5d30e320c7c37982d30d090c1e0808d4085e30aac176c2a906320c4c174c2d704210b8e11f826304450b4e37b857d13990a2e0168f3c850f178434c428180de1dca11dc3f50d65084e34e8b4c8413005c1c74207803e0dd2102c2f50a21078e0148aaa838b177c00f8fa4835308241c58206834f188c50b41938c3e286a0c7c69f0ebd062e312857482ff17743a2417d80d618020bdc06b0be905e62ee865882e7188c2dd416f84da1afa0b6c5ef161505ae01387a8824b18a4092415d8a5a2a620aac06d1419054e3098816829b14c426541338a4e141a098c4ab082d04be1af87ba825718a46224127873a1df2092c06f0869048e2c1870a81d7189c18b40e984da35d2073c95f055103862b485b50acd03361468278818f09fc09d40c1893e03ec07c800f001a02ac0138176811f0e1c2e2870c811701a421a40818e321bda031c06b152d016e28184c0809f11ec517404189b612fa019c04f01022efc0208033010201261c3839100b500ce04580730066013c0cb80490b9616f40cd8199112622d445e8899069e164c031856f0652057436a87711fb220140be854d024a12bc45d87e90e32142a045c033009e02045df819b070e173c2e28391166a0944119808b08b6268c45b408b832e013c019808107220e1c1288bbf166a08cc0cd88b5117a018c36a8899065215bc0248593069e10743da854e80c7066c1c385c50e162fac36d88be8067013c040819b033200cc21c8063179e023c001800700d2022c59a8b17088a2f0c084848717b617a45e4408f8872188421a408b80d201b459a80dd16bd018e21c819b032e0e1c1c8841d134602a402dc5f9049900ce0278081177e00cc020c22f006b17e45db4033809e06540408bbf0092066c2e785c5018e00cc5e7845b00c601cc5af8065006a2c5c0118a130182033a01acbbf00c62d7c0cd8195006a10943f5873d042a095c067802b0052021a01acbbf0082018c58485930c7218dc2b68034808320844118f630e7a108c0938214806b062c0cb8199092e039c3ac87431fb216cc0bd817f025e0db41a7804111c500ce0638197009e02045df80491612066c0c5838707221074019825100e6023c0458bc3006a2c5c02d8593019a2d7c05880e1042a1e8c3cd8ffb10360eac1d38adf0c7215c428b854a819b1074057812b141a2f2439987cb1e8a204c10986390c6e048c07387471011016e0278197006a2c5c0cd808107220e1c019825101162f0c063808f00e6027c5df80490b96173c02d8b5f141a2f2450484130e66250c3e588130c7218dc2bb8041065229c202dc197033202c410a87a3007b3fec80b83aa806b065c027808107220e1c0198251018e023c039809f049a2efc024837f0062184c5dd803d16be09e40588a5b0f36206c31c86370516125c0758035125628f41958577040900d60278081177e0e441c3803304a209343098bbb018e027c047803d16be296c3cd881b0c7200c40398049019a00d201ec1970336022c2e585cf03322834011805b00b207fc208403597762efc0cb839106fe2d7c13c80b11f2224943cd856f103618e431b83350516125c0ae803d01d500ce1ce80c7009e020402485cf0b8a0e441bf8131166a117c0a680e9006a00cc5af80b101ba02cc4f88b17140604cc13c4033833223d41ce806d025628344f88bc902a62c5c01985f102aa26f201ac19911ea00541d88b17006a27fa0a6c131166a066447c814d025605ac00a83b1162e00d4503416b80da28345e489f5033223e41ce8153162e00cc2f889bf02ab2eec0e2800c82a701b423d8a12829b0e741c8837f16be02c406e80b313ea2c5c50c8279002a04ce215875c8263066c0cb8069002e028a074c0490b260d3c20e804f01022efc0748b5f02fe1dfc403812302563e5410a412b8336065412b8a0e824715b436d854e81d3013c0408bbf009202c410a879b103618e4066c6db019a18945f540cd905a2faa063c04f032e02045df8049070e0e440638251123e2844500856f0b260d3c19480cd01d21b542a788090ef6056a074c3870b8a1c2c5f586db14290336031817f0efe3eac0ad40c7977e066c0cb8387072202a41268a1d00ca01a45af8063179d020604080cd032e013c063815303360e1c2e2822901522cd40748075128e24cc09186d50db61c2c4a44123809203340cb804f018e054c0cd822901522cd40748075128e164c499823b041e2fac3d986270dee02cc110864b128903a602780cd0336031c0a988cb11aa03a40cd83870b8a1b5436d870b11ad03a60cb804f018e054c066819b10da08a40548b3504722edc1c385c517d6189c09a8f9f0e1902060cb804f018e2f3c0a98049033603a45db88c5166a048c5f581350df218e441087511ec6108c0408461033606540598b5f0d4601ac0688bbb005604aa091c04f019a031c0a98bcf071a0e1c1c8837f0c46048c1cf88870a862b52091c04f018e054c06680e9176e048c2e283870daa1c2c0988a1513ae06a42eb4131809e1bec7cf8bde8247013c0cb80c7033603340a9820f009216f41c385c5003a04cc098889f119623542b7832902b60d3c2c9877113aa) (q (ReplayFast.packedGroup 6 0x1a121b7c48706dd1bf619082ac8dcb0c7c11246dd82c6045a35fcb67055e174c6b686fb0db608a41178d5f00ce0ecc17186bf04491b6e0d286d98c721b5e40987868d8b1bec371438f88b6362437d838f0cea35bc41d86c1845e40d235fc33705720842359c26304211a8e3518d610bd6360a351c5f10bd2359a34fc43916a5141e1178d5e81830d840fe408f811e141c06045b182c602aa283c3a10bca130c00b811d01360aa415582d5050607bc56b80250a0d14d62d886c90d963eea283cfbb1f7a14d4283469d86ee08bc2628d748d3313146d0467f9b0a13146c0467984e6074233bc24d168d19662e3850e8c9711541c94599839e18242cc444981561294051435788920d5a324c4731115191e1ac835b1699190e27c88d1097916be21b8a8d0b5d190638c86f08beb00940e741838b42060a283c65f0c390e5e03385f4851700941cb40c18a0e023c14580c085d7005c26c816302390a2e00b85fb05d613e427f850307421794016828a8bf706640cb811485170ed4145820904550bae01684bd0e822a3c26084d911a21674175822b0332045220fc3cf083d14ee27c840116750ef67a48d8e8183023c2fd808f0a0e14ec2e982ab0b260aa416a830506b216cc32080070bea18ec11780c10c563d2439c87ca8183174c15582a905aa0d642d985f50c7608bc060843907561f2c40986390df618b42ae83bc8c83005c2ea800d025a01a43158f490f963d14362863b9ade17b46bb462d9b4617b46c4462b9afe17b46c8460d8cba128430e46018afa1c1a2fec26d0e5d17d618985f504c208422fdcd850bda164c6d045f78bee361c2f38d828bef17b42f48d9e818301a40c585d305560aa416a859301820b6c2d98211064209842fac313044608fc10845bb95ae08422d9cb810bda2dba29dcd530bda164c6ad4507811e14ec1d085e5002e164c15482d50a0e100c2008fbd013604540b184e68a0f00b459d83d90b46142c29185068a77023c29d8d810bda164c6cc453b8a76023a2ccc7190d6114ee29d85ed0b3116c635a86b10a52169428445998b26133a2cbc26d0399165623a8437152a10ca2c9c2df0551161e6ac84c51aad15d624f80a68adf0f9c1d4456d8a7636022b4cad91aad159e2bc85810869108621e8420811f023c2a785ef062d153e69f854d81fe35322a5c4cf1b31146e2e9851a848b130c122454189f212f229ec2f11b2d148626185d309ea01a45b38d691ac2131423a8d65071210dc25e85570a41147e2e984f507422e046d08d870a3e131423a8d99071213fc290c4f90455147e2e984f500d22e046c38475071210dc1eb85e50a371004301822b0b3e193228ac0ff1a6912de2f78d871b3211d421b84330a7210e442484b689e3174c27a8069074235ac5b38d6108ea0e2421b84330bca10e41d587cd1a5e1fcc28a84e909e20f5c6b284010aae08aa28ac5391ad22d9c25b8d650aae15741158d6d0e0e13e459c86fb15c114467fd8f630961141e294809a89eb01a42358449086513be18f82aa899f040469f44cb81fe350a24bcd4f0bde356a22dc55d03160ef62d8843685db14b425e42e98af208aa047c48705da0e842f2808f092e133c17484c308b610f41de848d06a90ef62e98d811ade08bc00b84bd023a058c25f850102c214e4386856513be1c6461f42e9899e13bc17484f5087a3d243e587d11e8a1f943c684cb1ade35cc28183bc89eb35fc6b88d8b045e140c24a8c8903aa2adc082878b07be3fec1ed83d70756001c000846d08720e4c25e84c109a60baa267c309099e13be6b48d8f1aea3d243e587d11e8a1e3426544cf85d20dd47a487cb0fa23d143c684cb020234c2265c22f042a06fc0d044979aaa354c56c8d5708cb140c0fcc1f908c91256013840307b5119621e8f490f961f941de408f890e0bb42e9806705c61194047445b898635fc2468d8a86131314178c1011a79023e2e9806705c6116c0478b7d05e1023e19685d300ce0b8c04783090ba610f47a486fb0f961f344098857103a18e433782290d72089418286e30dc215243878d4b1eaa3522047c5d300ce0b8c047403f87be100c01f81d51911123628184bc890f17c418b446589860914178445b8ba6019c1718b7305e10ba66af822f1ac610f47a482e90f961c644098d6d01d71bec31c408f81d6023a20bcffb1e910dd60808d3685d3174c6af8d63045e3d243e58f450fca08541ba855e854b040469d408f8e32174c18f82a5011e1bca152cfaf063e09bc17482a4882b150c7ae43ed87562d4c3e881d50f1a3d1c64343cb9b0a2df41888d968763174c1c784750866256421c83ab16a61f340ea881d0f0232421c7c5d31b12077e37d81de86ef08bc6b94157845e055a122c199032e04620efc675107220d441d8ffb1026215c3c683ab03be18bc0d240eb848a03aa1bac46104ae19521abc44f04550d3e34282450422401c2e2856300650bb61768317065a17c415482ab05ba0d3c1ab43718522028a1abc321070a0e1c0608279089e0d5c1b7cd3506db03fc6a4435780d2174c23a8311086e195438f8562869f1c641a783559a960d4e07f8d38869f01a41a740c1870a0ce419d80690baa174c0458433018202a21a7c55d0316113c4ec434b9f763ef4198c52907ad0cb608181011a550cae08a8fc302390c9e40987ca862f34bc07f8d448623) (ReplayFast.packedGroup 6 0x1e2c7b1855f1b1e13146c540cd86ee028e196843d1b1502161d085e5055e03d424a801706120b4c042838b05f60bfc179824d033e1ad4053834f08720f542b44085802e0b4c55985d5001a0e842f280f5092a0abc1f68569010a0f4c261869d069e06943c58ffb0cbe028c06683d70c3a11b423e86c91f761b7411540cd86fa0f7c1e883a70c9610e406640a3802e125430588c7053619d41eb80a30932058c22a43d386fa005c15783d307aa10e4066867908e6187435c83bd034a068c11480ab0222058c2208507037e18c452143bd8f161e247fd881d0ce60ef2239c3d10c95021616980170742179407a849507da15a41848ab3049a0844101836f02c61104042860707ae113c24c8454889f09342ba867687db005c1698ab30742179407a85d309ea11d421b83d70712146a1eac3ab07da1f443608d5e87a70abc0e9869f0ce9044e0898672810b1254157819f014e10e41e982ad0d6a0c6c04243d3855e174c15182dd157a02161a783ed1ad2357c0428d6c85a70ae4169419f833e03ec1fe861c869f11cc2f785b285a70e842f280f5092a005c184856d0742179407a8521092a005c18483a10ba60b4c18f83d3089e161c2e584e70b850b4e29085d3055a0894170823f05a60d3a1e9c865086503d61d085e50baa121c25b8017001a009c1ea83d30b320e5c256816301ea0e2c17d82ff049a18740cf862b014d12b600b81171672139c2e08581072503d62ea8017001a166424384b7004e0e5c1ea83a1144a17942e980f5098611cc08b85ef02c6152c27e850504561974328864d03261ab41b486fc81eb175400b800d0b32121c25b80270ad20f4c1ea83a1144a17941578377087218b431d82110cea19e430e85270d9e141425680f50456058c1c944ad802e0294256867f82c608aa33cc299053e029a33ac8c70536029a325c5d31f89033606688408c77174c1ad835f0ca918b61d085e50ba60ab4099862d06fa0b84356865f0c9918b612682030cee029c255861c8b3300040138308896f121c27483c90baa174c00b800d15660f5421b84330b3612da1bbc3ab0fa21e340d2832d06ed121e1d085d5090e005c0968027061215b62b685988c57128c22a45b38d3236622ccc5d3057214842c3c2e3042115b62e2856c8a43174c18c82ad06c2089a28fc313067e0892243c5d5025a0f5424344b786ae13f425b85210bde147a25bc5d3096e13c2243c4870ba610cc44785350ba60c7c5998abd0d5a0ab229ac4370866166c2bd856288e735a42628d64874711cc1ab436f814629340554355867e0932074c08f01d20dba178c2ff0da503a61aa800712be01a400183a10bca0bc407484c30a6a12fc25e82bf0b8608241d14535874217941aa800712be07d459481cf06c20afc16f85b2872f0bf41d7435586aa005c17885d5001a009418480e9098612f41458ab30742179425f839705720e8a1d7c5291f750e8e2cd85651fba08442e9856104ca197c28786510b8e12121cbc355002e0bc455983a1072e17921aac3a105e203a426184bd0baa174c00b812d004a0a2c1aa856d07450d5600b85c30a6905ce0cb819b014503a615785d302e603a41aa43a385721c02074c173055e174c1d18d591b1e3d243e8878d034a08a41178d7501d2341a1d1c5ed02e60e842f283a3000e019c4af82af057e161c1d78fdd0b660b7c2cc45b38b6616ea1d7c4490c5a35e416f83ae8b0f2d8c6ad8ad705be19e410843a3802e05cc1d082f10baa00340128209099615b401282af0ba60ae438085870ac217b4315863b0746323a2c3c4491b2635e464883a3887a08bc1f383a28adb173c0cb864a8997132c69644498df6021433a8d71082e20e2184c341067e1124184438f85aa072a183c7cd0df6207433a417385e20abc2e98069060e05cc6c28b6f071d05ce1838069055e175400b800d004a05cc5be8c8d07ce0ea43e8878d034a08bc29a8d7482e70bc40348017074217940b98ab3072f01a400b85d5001a00942e984f506120ae41cb4085845e02121cbc5d300d2116c2ea8017001a0e5c15683210ba609cc1af81cb0c0a193a1cbc5d305b6072416f82110cbe194432781df88f21c8a0b9c3070baa01a400b800d03be05ca184c38506820cfc07d80a2860f01a417882af0ba635645b18d5308b6357437d8675106a215c2e9806916c6116c6ae8d590bda356c16f82ad060a1b1429c8437086a12fc26084790a460d5a178c2f10cfe0c1c1848d8b087a161c2f68d991b2e2ddc15785d30572158416f8d9b055a1bec1cb869d0db514d615c80690ba60e5c34282ad044e0b6c0fe430785e20c1c1d085e50b0e19fc2f68d991b2e2ddc00b806909860abc2ea85d305720b7c2b082ad001a366c1cb80250df61a7429a86db022e10e40b1808b086616742b1430786120bc618382af0ba60bc41aacd531afe3d243e8878d034a08a41178d6f00ce1c4a178c30706aa0bc42f681011a6e34fc7a482df0ac21f2c1568d4110ae0c142a186c48a7b0b7c0e543078a7a0c1c2b641df863e077c7d74307860e17b42b0854a860f15a403482af0baa005c00680250e0a0c1c6cd8377010b1bec0424307860e1bec33a88391ff60ea408083e719091c162b48173855e0ae40b94701872e089c0efc1c9055905ce2e981df170a18b416f8173072f0c641cb46ff84da072a243c313067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15921a2c35905c106060118180812b0d1404a87f30b82059a3f9c095043d1fb614886528fd30a4411147a989561ea23c0c2c50f0116c614a8b86875f0bdc1d744f580d205cc11583570b61030617984f501823eba28fc5d300ce147c55747df85ae0ae415445ab8b5608523b9c5d909be12fc25e86630b361dcc28747dd822a046c2c281668fb715e42cf822a8f8709940f781ca8d6709bc35947c18c461c9432745478a8e38cc71585431c51151e75285490a8e3a72134c62900de0c6413482268b5b00842d646bf8d7e3b5c71e85491d951afe35f85470a8638ea35fc6bf1c8916be2b385ae8f7715ec214856486170adc18541b5858a17840da41ab84c206aa3dac2df0d6d1ece156882505551ec644187b08f5b1bec71747179192158a286c50d0a1614941ec436386c60ab20d5c1e503550ec606783b101a5162e2c58166835708f438b85d303551ea614f80f88f2f0c6418f87228e2f08f413087168f2b000416282a90f030a1c155477f897a00042ef876c86c30d8414982108efb07ac2ee81b9000218fc484477b83d618fc0e5439388fa2902062c0a5093e03141c945af8a4616ba320c61f0c811de61d58239206d1dd62bc85230b3608aa3b6c76d1ff11dce524868c8edf10fc212476d878e1aec25f475b8b3e13023acc11101551d267fc83c30a461d6a3a3c79710411d162f085dd1de5184e24d8612811301ac04445cd873a17320f4c02503d10fc603383f08b3300ac2cc445b8c4a116a002c5dd00091d0e2ec89e48d9b1764366460b8052182a33ac01d0ce91b961cf8fd08a9700ac2a541fb803a07ea2fec6230bf913d631386e4818f122c06342e380ce0b8a0c7c62109e905f60c7802902f914ce1ce802b03610cc62998330880310040ba4739873a3f22397c39b1ec11cb603485948e571f743274729805a182c4158727853a20ba38fc4910b191c4e22f84308e0b11d41ec41b788ea0f720d5c1b5035606da380c5d9010918ae2ee862a8beb07d42fa40898c4e022237ec39b1d2d1b767dd85bf02cd1b4e0ff80130371001600280090c550c761ce898284d711dc3f641e384520e8a044c17d04d602240f18223063a07cc32d46cd8d8e1a1a360c43f045a277a35fc5451da11a7e22283a68d3b1f443f58a588d3310043668614869f0abc1a7467f82ce046233bc625086d19d61208a468c2717042dc84a10ac610c20f4c61303d1084e13686230425198e363868c8c97090c0dd463b8a9210920f4c749188e07a454481cf03720a341b0895f042118b624089588c5724240f581b9101a06da1f8c62307e1182e2408275107a1d7a2e8c68f0d0e0bfc27b40a38c4a028a2cac6210b29173631285d68b873a642ee8f148b7738c42ee8e7a8b670f7c3ed45ab9f2e18da188c5750621161e117821487d70fac2af4575887a295a2b6c22900ea088c12b80b88ad3140c1ee454f8ef61ff223fc47f08de08aa2a5c50508fe0f72283cf170bb23c52278cd630bd6363225bc6830de50e8e0cf83aa81470e8c2ad8555014502160428494874710dc1d18434895b0d8413c416582ca046224bc4fd07b5121e17c86d288e7064c0b186610cc5113e22785dd0bc2385a227cdc70bb23722224c44f0bba1122227c44f1c59107e20f85dd0bc23caa227c5d91c5d11262f08e7888831d443c5441f9d42176474f43ed8466085a1eacd150bc633f21e9cad301050f466da85d91b650f2e11c9034877b38442ec8e0e876316ac0c24377888a08e4041410f80b2043c02f4371853240121b7c22d12162ab20f0c88d03c2297c4184367847234021a7c6f90db50c46117890c861317c42f48ebe83f707ec16481b285a7174c3cc42a7839a074417a820c847f1314082419f96c21f2a0b1c5d30e321db40c940f586ce0612074c2d503a1023e13681d0807f16d42df8508806f023c0748037007d03362ce8b96806f0e8415f85e5005a03342ea8017001a01a40b1803705b603d20b1c3910b8a173c0cb819b06aa0a9a07ac02d12be16ea01bc02d039e0ab40f78647006d03362ea812c810b00b44ac81f51652073c099841e807f03a40478085007e130c25e850301ea125c0668067033e35a46b18d6b1abe10f405686be819b021401f84c3097a140c07a8497019a0abc18b85ef191e36440ea81a30a221e2a07ac4bd09f213fc25f85d300d2154406683970146065c2e840a380d20d5c1158469086500fe04280f509960e842f282af007e001c0338163092a028a0b1c50302c6067e2f7854e82c735a46b18d5f1ad611240568d6c807f021407a84cb0742179415780cd062e17bc0b18503033e00fc1ea83d707b610e4000859907a6113a0cfc085055e03d426580cd062e058c28184bd074217942e980170222067c11f83710445067e157836f0452231c0d2878b077a3fec35c83ab033e17320b1cd91191e10f40ea8b5281eb0214157806901ea033403484af074217941e485d302c617bc23a84370866157421c82d307620f52169c3cb1b41058e1e48b67062213c207acd4f16c617bc1888d5a819b17543ba40a3807e0f6a042c08500ce01a400380030742179415780cd0ad2028c1ed83dd08c203d401fc3df07aa0ea43e8878d034a141c21e803e81470abc05184c3069e13f42828397076a045c0cb867e8147028c1ea40cd874217944ac84610ad2033407ac69d034a) (ReplayFast.packedGroup 6 0x3d140aa82150bda2d7c12b8bc908ea02ca3e4c17300b110a618285bd0b8a00cc2b284290c4210ca214c059060a115c21485f90ada0aac2e285bd0066159407282af08f605cc2e48b3516be08b4360cf8314b5172607f80588adb2fcc605830d176d115e2de85c50066159422e845708ea021e02c80ff010d115e2de85c500661594136812a82ab05542f68bc88853303c5dd830d1845091602c81950332073c4bc811f11f5073e02c8195033204a409088ea82e703fc5df40e58336065c03489fc817709b43bb405980b22ebc0cb81991712040c5d382c709be046203fc0170336065c43840598336065c03f8b31002e016403380a502e600f405d4059848a01fc5988017055e066c0cb8199108a001c0348b89174601240548439022e130c0818ba70f7e2e742fc8b8d16a63d6c0e9853900b200cc4f382a3039d01fe214807f16b62e240818ba70f7e0394036807f16b62e240818ba70f7e03940aa8b9f08f6066c0ca80d1005221aa072cb9d1712067403985bd032a065c1c385cf0b8a0e445d18457087e03942b6891300ea05144b3899d049621942b2456d974610fc5c485bd032e171409e81490296251c360856510ca2e62072c19b032a065c43b407f80fe02ee5ce87bf0ad901fe2fc85c901761184072886d10e618a422e806f171210e401e82230756095c3e487cb0eaa1d3c05c813d00fd21ce5c68073070e0e445cc824b045a21d45c4486d874201cc0cd8195032e173c2e28ba308ae10fc439889e8b93065c0cc84c310da2e9c26285c9173921b6072819b032a065c3df8b9d171221b42228877913e04f4454486d80e6173c2e2845e817717e443680e5171a091415780ba839f073c5c94875833606540cb88a5027a226205dc1a50f0a1e2c5c487550ea202ec03ec13d00f903960cb819901ba2c4c008811701ca17e4436c2391719039606e856d09ba2e742228b1300220394214486b8be22e4a2b6cba702062e22214c5f9171909164368b9d048a21ac2228b30848b10a42b68b5b048a21b45ce819b032a173c2e2886b1662115c2fd83ab00221f2c589874f01ba01fc439c873115115b62148b5b048a21b45ce886b166217ec1d58003002200743e487cb16262e343aa874f01ba27a403f822d173218a42b68873827a2e22214c19b032a17ec0018001019e21cc2148b9e90e717c413a8b9290e3029401e817290df1bec36d486d803e17ea435c0170bf521a608080ff17a9219e07f8bc290cb0c7c031484f863e0ab2426c19b032a09c4067484b8c4629d2172c0011ff102ce0cd8195032e02cc172884b13e601d4493484b816202d44cc4845809205ca39cc5bd0b8a1ce42b24841809202a23dfc197033213742e443b9877212fa05bc3f9118102ce0cd81950f7e02cc420807b114a02dc4594841833606540cb889b016e225a059c195032e01e40598077121d1efe42080770f7d21060cd8197117201ec45047d981fe2f3a3eac1eb03951efe0ca8197125202c448a478f8f3a1e3c0e0421d8b7a0e1c2e2837f04391ef629c830513bd10a60cd8195090228a210ec3210aca00ca0bdcbc301fe2e720a0c09f002203960cb8199028100f61148439032e0664072803d028317ec08b82af098640e201ec03d00920e842e785c50fb20e1c1c887be81cb0e842e785c500921f6404fcb8d01fe2eda01ec0490742173c2e287d9070e0e4412a821d028210a4024806f073a0e842e785c50fb208a421c809f001a0394016817b162e01bc1ce800d005a065c0cc8bb70f7a00f43c547bd956e2eea0bdc84d032e066407f8b9313ce17ec08b82af09862d4a072c229033606543de817b01ca210442587d5109903965dd8b1701ca2eda3dec7bd00de0e7400681bd005d1f563ea81970332075480b8b528f7b2114037839d001a08a43de884a909b03fc5c647bd84da1ef2425cc150e661f443c68bef034a1f5615785fa8f7b18a41ce85cf072204ac32a86ed1f6a194401790050c0a1f5210ec3a10437173c58e4141809200cc10e821b0742173c2e287d90452212c04f884508720e7442c847500660e342e78391109a1ef40ac9005041a0504327831f0fab16f41bf853d0e451ef623083a10b96065c2e28199109e219443383e7074e1f243ea83cd09d213043de4867982a2fec62b8c5d05be1bec15482af0db521964328b9f10320404624486587ce0e9c3e588130bda31fc0758c78909f0c7c019484d806606f40a081590be20c7c5fd8c5718ba2adc37d86d8909701241d085cf0b8a1f641c3839104a9211658b884181fe2c4a0a0c391071a080c2e783a10b96104c0ca81971082212c422893112c224744e98141176d212e6008a0b183521160ee81d917dd210e19082aa83630e740d84705805a1c12420c9b5164e0f9c628483b9f02296a41cc4e109c608aa369c5dd0da506c601181b090630d7c190482d856e0aa2412c5db0c35207e2d1850a86c714b4524435d86ba0d8a129c2df04a6164a40cc4c1097e148c2d1850e8e6b0b7c40b47098e121c342a98b028da300040e381b282bb13dc2c9815d058a1cd425e44f78da213dc1764817839e0a3c0e84815805a09940e6829d1079203e38487f5162a1c2a406c64f08fa1c8a404c33d0641201e17e82a8900b14a429784bc90071ac43da88018a4e0bc23ffc1eb01391ff614d80fc8ff3177453247f380d2)) (q (ReplayFast.packedGroup 6 0x168c20048738bb6005424a815f11b6256429185810b4610140bd419587f2176c28183db07ae000405b8195098121c636386630b061a22002c5dd000a175a436c06905d121ae1ac81bb03720bd41034869888a08cc31c4867863e1a1615586850559210654d8ab907f2168c420484d897e12f42a884fb02f51eae08e833d0b15123e222873284f30a3c101837b04f104c6240848f026220f2342c2f302561a143d581ce908f007433a81b903760a540aa42b58b5a017c08682b4908b1c6430f81930f3219843524841803e0f0c7fc849907e120e62c48116904f39740348ce88ff301bc17447f38aba3e9a3f8c02d1b591fb622282390db51fa62f68e188fb719443ecc4310c991f262f58f1e8f8b111411c8f408f7f09940aa448d89ba123204fc09f09811e5670585031bf11c7e60281168cff09b438f808e896f026c33f42a38ba60a8c25b47818b3a00040bb83c10936121425e855101410e462608391097d122e14e82f502a9119e38c861f0c9d031e24580c71f36119a3bfc02707f60f62218c3690e450f1e21784310ba6000c1e3477588ea188403f84d509a2021c0bd80070c910c0e2ed80b71efe289c0008303150e2a6a3b6c35902a91d5e1ac82068e930aa41ac82aa806700cc35e474189be12f239cc29f0fd91cb62d38ce10466388a38ac581094205ea03cc4a500f11aee3538a868d671acc11782391a191ace67c82331d191a5e28084c0866f0cdc1ad8154891f120424787f68cb70b4c1e34647872e045a315c02d076a14ec0bd84ff08fa0f72303c4d102f517ee2e98a90870f136c1c345f9893e1ff22e7c5a50c99172e25c868e8b93168c2d286548b8b14ac58845bd88da05ea2d7c2990ca1169e11c822f19c9168600f84dd08590dbe3e8878d0f963d14003836e8b2b1d04547859d02f506562ce857909a20bbc0bd8195155107c62d085a7098107b60f681f102a9020630f8080880b126420283c28adb168c1e184990801033625e80cd0981146e201802700b908ae00e822a89eb0e0c17d87dc88ff096c3ab445b82063a42216c42d0979115e24d84a70325110615682a90c8e0cdc0aa403380661e0221bc0330f2910b6019876c885300cc359440180661d221f8c03310710d860198360872300cc2d7438780661dfa060c03301810dfe019877486e700cc2004005806600121abc0330c55084e0198212866700cc1f842ef806611fa051c03301450ba6019845a85a300cc1ab42878066146a140c0330e59092e0198594848b00cc423423b80661aea115c033050d087e01988f0843b00cc3f8421b80661a5a108c0330501081e019865a83fb00cc11d41cf806607f20cdc033040d06660198372832f00cc1994175806605d2050c0330141065601982ee831700cc168417b806608aa0aac033042105062628f5a824b2ccc15540e5806615e411587db0b3a1adc35783d705f2181c38a409f80660f742ce8a8f097a190c1744087806601fc2198437075a1dd41eb407b806601fc55c8fa3000e01ea03fc3f5088e10cc00383d880f71dd421b404f80da013a03cc099052d016607c821f0fd1012622089e8807b150c212403380f61efc024803302f600f42e585bd0b9e171402c845e80ef004c3fc4059802e13d2024c21b006500d626f82c70d1d00ce02c886700b203fc02c807900fe01cc01a8049070e0e440cc8bbf00f6062c2ae8003006601dc2fc85fb013e092c151822d010e047c47940b38f6a0b7c573407f806a0124092855d00f721a402c407981ca01260cd81970b9201e459a80a900fe012203cc03502aa21942e48059179e2d7c21f80b301ba17e458b8141045201ec03c415580b20124043844500f7047c03d408780f210a203dc197033223940cd819911ee01d444a4079833606540cb8079122601d44544079833606540cb807b00f2225a01ac5c9010e05ec01a8155166a01fe033807e82ab066c0cb8841167d021e2de85c5010e1594019821d02f601cc1c3819902aa01ac2e48bcf087e091415187dd000221320aac05902aa10fc3ec415580b21f642de85c50aca00cc0aa837f16be15240e7437f80e601641c3819901fe091405982a301ba1f740088b16839f01640ca8199133a047c482415582aa0162094c06d104d048600881b080ef01640cd8195032e0664094812100ee073a043c0350b922efc22e8475006a17245df806f00e6021c1368777070e0e442fc825480ef224403b88de806b066c0cb820f006a0dfc4208b4286ff00d4107804900b2066c0cc85f917ee08b4214811f06fe224a214c19b032a065c4b3890f00ee22921c6c22d1e722ab21bfc1970332238403b88f682ab03fc5f5403582aa00d402c80ff0bf22edc1168f39041e0e1c1bf8321176e0aac11687c482e7118412b8f8a82ab083c01a838d0336065c1c3839106fe055439e8049015217e410b822f1fb505560aa80e581ca016407f8b3482ab1fac107819b032e01240548b571692055421e842482ab2d243e887eb0a8612c45a540b380b2066c0ca81991152047c44a4035860a00cc0aa8003000e1ce42de85c50fe601642b2806d085a05cc18282ab00b203fc1578b3516be00d41c38391033a08b412581a501661e1c12b8a6282ab0c1415582af055a00cc2de83870b8a0e442b280e50bf2115c125856d08520b7c3e485c9166a2f9411681a50f0e) (ReplayFast.packedGroup 6 0x33c400885e70bda047417d8ce909be02123dfc02511760b5416d82bf0f7d255e62382c30e76042c1554247803a091a4aac10119a1253e2e9831f05561bd415786f9129d1656016859492a7040466b4951804e0ffc1ec849f002201724a6c5570aa2181c25e4165857e13640b2494b804a23ba059c25309721ed4059821b1061252638c8b96928f01bc1c846f18ba60d0c378492f81fe334a2c2c11b022a23442c2492d800e21f2207c805081e017a374c4d702f513de25f85d905561ba427b480d857624ba384cf49087a256a18ac379070a0c5430f892c86871c241a18a508f3f020432083150e11086e16f821b1f6a002404742fb85f633ba1eec49107b9122e2e98155102a09940e6848b10190bee07f8cdc843709b42e982df0a7a023c15482ad05f6001c18c821a87bb1e7c1ee4785956e3e0410a46ab845a20ca05cc00f127501f611680dd156e096c3c2878b0eaa1d4403e80b889ef12f4154868b05f21aac27b49458bc2176416380550e8224d404d82a90556166c40286e90a1e1aac34549438fa212c2191c2fb066d026604c8322921b0bd417d82a88d970bd448646b586b61d5c0c582a88c37129407b451d8ba607cc36586b50562186c284c5250a110ec622282390092287a03cc37d0761018e037804f025211ec03182710a3a1ddc03c80d4927b07b4594480785ee201a49dc39d159524e62e982df0f2e24de110818b055524d626e84df0bc924ce18c87df02a924c607f8e2a902f174c4bd40e7805a205c0738440925f294415482d502a924b615686f505560d0c1798154840308040aa492b8df625ba336c30d01c61e84370466b889a04a21d8c29b076119a64958669144219b451b46698cd619a4511492b93f627e433389f6892f0fdc24b41638902058a229c453078124a62e986550b921ab428649278f72120423946478c8e0472492c55102f5248e15f8aae923b1a24347852d1851246607f8e4c922f00b447749158cbe185a487c57b01e2159231ac5a30c69243614781c3040516562bc88d10b29227e44f82aa91ab00742ee82c30566035c1548757037519f633e8800856b005415a489d8ba626ea442c475113921de17a8884826300ac0984241848221da401c2df10050f1601583c4818b001c062489b803a226a2cac02d0b290576416815c852b0bec14a48cd919a1c52438c5d910e110162ed840484570b341154171873a05c21c9c61f07251f0613087c08f7716743dd487986262a2a044c029011107a600981e88cc717643314599800e16623abc2f50ead1ee624088d48dd30cf437447158af621e2295c52b0e290b8e31182e2850f0ff414342b18d6a169435841078732041a13dc22f0f161e8c0d081a5042e0854173827b05620d343dc490b8c522fd2480c239156d025e04b845e91cb161c7c081a2895708bc47240d188e212ac068449d893a1952254c525095205ea2e7c5a30b9d034606884831201241e27e817a895712ac3264905832e1302480c47102f523fe37a859f0de523ee1ad81ce852b0a547fb48f98af6166c0bd42918522055247bce1311eb03fc73a48f38a060f5a478c7eb0e7a1f847ba8a6691df164c0e8c2df03a123b638c883091d7166c28785bf0ac923a642780c1818213ba323c64709790aee15d82c102a90466007872e81370b1c15584df00aa046404d857f175515a6015856891cf18942ae842e91cb08cc66448e380da00ac125410d821a0182470c155048a237e0fb81b291bb0e7c54e8dd691b710a411148d7887e0502428c7c710a117fe1668f7883c317fc0f048d580560f62464c5b90c422322076c02300ca03b41d84699805a0732181c3f90bb6185434c86c90a5a0c0a43ac3f910e903d606880f501a505463a687c701060eac0a88a3291a708e44f548cd8b6e16fc62948cb8ac610ba464c4790f311ba637487f4804300841ab48c78b72171c28448c5888e05ea450c8a1056504fe36385d3027e230e30d88c1853a080a45ec42f06fe0f7245dc2a903a3074415647138aae16e42da84c10b461c4a03fc46900fd074640b81d112be0cda45cc5db0b4122de15f8a5090d7177400e886a916b111411c895b075522ce03682e89157130425f88a789fe13540bd48a3803e178c450c2c3113f21ac154489d8c4206dc00383d70e2a10ca2e5c6e90b9510b626d801b0bbe10b239bc737084910ae25e84ff097e001c321842b0aa20fd40bd48758bb60f6c1ec84050bb621d240fc3db103e0f62420c02d079b176c42043b98bbe136c1df83b91ff106b61f383cd084e13a429c81ad075116f623e85bc8b0b161427344ad858e0aa2149c61f0326195414984ac91370b0c159800d05521754435478f84b61e3c7c8489982c20caa123c897105a0b0c15582a906560d6419d8283110a06ac0d981cd048e403a44bc2c30b251636139858d06ca0742368c2450da1225616f86b4910b0b840f2815486d320b41b4888504ca055419b8339112a070c00e81b2912b20b44428265066e0aa2449c1011bc1224607f81031be5223e07f8de681bf39d406f8e68911b03fc445c1031bf522161b4882d04ca2a2c0aa4883820236a2416c2d5105921fe2e38fe48857001c00183c108560f6243ec503013d21ee1ee8a8f0b3a15e4468817a814701a405148798b3a12640bd4877847a05541af8369044d14c629886ce90eb))) (q (q (ReplayFast.packedGroup 6 0x8cc0cf4361888a067a178cd251a4633b437d855b1f32038a16bc3d90a4a14342eb82f109220b5c32642f1855a0aa447682f10d610b5e16b83611251186e30d80f70a5600dc00381b70b36158c2e0806f08ea18843cc849105520ab416088ed025d186e310839d02b116662228cfc8ab708e41178d0e87df03dc1ce843107de0a1c2eb43ef8c4211d401b83ee8aab18841ce81ae833f067c1d3452b8a56150623a8621086615ec07b80370ac514ae21884750c4210cc2bd850b8b360f5c1438170886311d431084330af603dc01b85630857167c4644401860a0aca1f7c53507ad0eb601b84750c420b9425183ac86e703fc71e43318bd6383a172c03708ea1884328864d05ca10c2125c1d9097d06a637d886880eb01d407bc1a908ea2ce407b8007145e155c25c8884835300dc23a8621035216e412583d911e6001c1f78432849716e401b84750c42129c328864d097a140c21841a9835212fa0ecc557124906a62ab8551049501d623a8621035210bc01b8433000e06dc2cd88cb0af201a422e80751c2a37cc6f38cdb1b6201ec3bf885f04660c347078c9d066237120d4c07508ea18840d481b707ae001c2508df3145e01ec0fe859f0f3106a603a80370b9e11d431088e31c2a34e46f9807f00f62fd41e98e0f0f32336c38283d90b4a10046eb8007004e178c2ef8a2f0c3632740d48e110c0203740ec86fb1161092e2a0817a81ef11d431083d9036e13fc25c852b085d01d623a862100ea03dc03f824b000e28bc21985570aa207f40bd84f907ad092e3ba842b049503de01b84750c4203dc219842f000e01a42ab855107b206dc29285030502129c3ed40f7806e11d431080f7036e0f5c00384a1145e155c1b9852b109a0eb61d6879881ef00dc23a86210a0613fc27c80f707b2001c51788f907df128c3ed40f789fe08ec29584be80eb11d403a80f7145e001c1ec81b710c20f4e03d81fd0b4a23221d6c4310e4619441be86a48307128c22f40f780ea15ec01b85630b3e232403d886080eb218423a8621085e00dc2198007036e166c465857d0af215fc2e0850d11c6060c034845d0b9e01ec3bf87170cb6217c07b85df0d4e093c03a8cc7191632a46418cb5198605a4119892a80eb01d46cd8d4b1b2a35cc2558d57061a0cc60ee89c080eb093c03a81691cee33b4739872d01ba1bec45f4075875a0cc4454899b122626844cf80750cce348a1d6c96912da25bc452866701ba348a198c62f0c62269c45689b3016a1dac4ba428182f6117c2cd842e81470f4c1d340879f1a2c7a01bc475006e1884219800707b210bc2aa855b036e14940bd88e708ae142a01bc331057211d419882810696173c1d6893b010e045c444859900d218841f788db075a028c27e85cf127613a423a83310502238c0348677005a21b42268439006e2574783403790da1c74472803711ed159e07f8e12806f0abc16185cd058e00dc2b380ff0bde38f22b3cc9d1bae371412d856691cb040442481030bde369a424c1031b6d1c7629c82c70e3a20e648c8de68e3b20e426288491d8d1bb60808e4c87df11d42e783ad127601a433b80a30b6e00b40c7862107ae0dcc3cc88450e3a1bb41f74839820237aa1d6c47506620a041a585cf075a001c04386770aaa1c7a1a5c2fd06950eb6140833108ea173c0db83ad072e20e438f48bd845e3d022b3c1d511c912ae2558ccb04723542140c475004e256414083d9036e149425083fb075a0eec2b388450a15159e2da845e8663294419843ad87b20eb44b5408788ea2ce4310839d010d0cc62e784750c420e741988b39117a021e00382e90cee021c21985670ab6139c442850b09e6211245ec5cf066211d431083d912e201fc1d688bc92e3173c19884751672028c0db83d90c4225ac473842f117a156c22b850c92d70f64250858108bd173e001800104950cc623a86210236047419880a302ce2a8c2c4842e85cb11d431085cf0b3e06dc0038a2e80f711d41fc85db00f60b9455c45af81fe39da128c62114e9079e80785af04a101ee310847500f507960f281e702a9246e116878d123525961fc87b892c703fc70a4663845e10f436d8951055e28ec411434f8cc60d3c3664951887a18e210fc5d9005a087c56b82d505b6055415d82ab067a1a3a39fc3ab20721f2c1578f45174916a616382aa86f3069481c878b09863d8c79b41d1800e074214fc4631a8d0a762e9831b055a0aac1b282a31665098e21e8f59084103e6189826280bf174c07c82c300be0de41be831904aa088202fc027067e0a744178403057e017a14ec65f053a0a7c39f82c70bc9017e01385d3105e0554302805e867f174c3278aa50b521c8a131c33f044103e6137826304e203e20b5c2e1066e0ab207cc2bb0f660cdc1918807056e25440b585e501f2100c03048df91be342c2f68d0491bf17c42f78d1c8a33197c327405f900e017c03080030a3108f6009823d11bd0806486820092c303fc66d45198a32088a380c87703650bee01288bb05b60b7c38086c3039a24f417d89371a26179c68849378ba60c4c49b42fb804a1c0445d82db127a1b0c4ab82bf11760b7c155830505f625842f38cfe92c307344adc1d30f7f08bc4e0470184ca009445d82df0e02040407f87bf19d91c0666f85e70bda33743808cd88f7f009445d82d50f7e0aac16f828301fe) (ReplayFast.packedGroup 6 0x19dc33ece650be2390a1bcc43d109e0aa41bc8e508cef181c0598677016602b4427861b8be23922303c61b0c0e38c47218e7b03ae213c1568e51060a1efa33bc84f0ccf02b471a465b9c8618c62f58e7a86f30abc11783788c5f02b4711461b8daa02cc2cc861b0c0e2f8c5f38e311cb639f42628f491ff609ec4278e508c37166436a80b30c0e2f8c5f38e311cb639d473e884f1ca21856288827a8c0f02cc056884f0b9f17bc71a4599873613ca2c5c0ad1c8d1426033877685631b1c16f88950562142444e45639fba20322aac0170e5d0d1645182b2827f0e643638159027e209417a889c836b176c41288c10c2902ce05981011b5d042e0f582c5006610dc0da82ab0032042c4844113803a2282082c4c1097a1adc2cf8948816739a40828113097a13042aa82df01660ab2145c2a9068a0aaa089c55502260b7c082c1051cba17b4737411385520b0c089417f8faa23ec0bf4113820a39740898e550b16181a089c1051cba181c71485cf1cda39a415682a9055e25042aa81051cba17d445d8ca707ce166473784fb0a02044c2e987c519d60a2c0bd8563043620c4190835b0cba193a2b1c5610aa9044e45d800105520abc156839f0bae158c35c86130986044c1d44613897e191c377857f0ac9173e0828e5d0b9e181e2f48e6a8b9f39a42ec85991cde1b1c2b14599820a17b472e45958bc616822b1c39f0ac6175a2c5c8b91cd115562aa8e3a8ac7250415686b10dd6188c4184555820a17c472e43a5858e00443b940418a0613fc27c85df09b601041d2817a8a9f2b3c0aa4541803a00ca177c2ef07b1041673481051cd6150407b85e71cdd15060828e6b0bd638ea082ce69020a22e472a41059cd2041471d802d11760b5416d81b709fe14ec2a0866515ae0ed40aa808502f60ebc0b24541836e13fc29d802d1cda087e10f83b50dd1041608288d51c51041673485ef1cde140c02d8495097a329c261857903aa134c1cf85bd11e60f7c14381051f6a08bc725453585520aac1ac82e105ea0bdc537452d8bb22ad2295c5ed1c61142e2a98b1487ff009c0bd85bd07fe0f62282ce2d0bb6389401b84651c5110260808e2a86df10241b744fd8e32164429683c68977339c5158ca2811b1624046816683df05540f782e082ef05dc27c88cc85df13e41774487888608cc0d0878b13821d447b184ba88eb182433e44699bc61cbc69843f5820638521e3c6af090e1ada1a4c3c717890b961a4858a80ff0fd4234807f08ea0b9226accb11982075c65743c3909a155c25f4123867a048a050c01f1896137405083c085cb174c1e140fd803e137462583c107f6007c07e84dd09fe0f041fa83cf115605ec2bf82e488eb00041ec426b88ee11d413544358aa22be21fbc621086610d423581d881fb13441fb83c10002190a049c5810c0d012e14d84a50126012c07e435d81aa0d740c2444b802a1d721e3c0011535092e27c84ff0696092c26a85d3078d092e27c8469114e092a1e3c4ff09f20d2c1e383f508962aea1e3c4ff09f20d2c45381d9078d135603f81d9085d12ce119855b19f912a64398cb48943006c49d421184221a1223ac06d005603d425483d8842324341898319040e0842229c26902a9112e00083c28083177c2e8857d008110c679786fb1e550fbe0bd83ef0856176c20c442b8036135422943ef89aa27b21e9c15508520ee63308650874b0fd47fc83bf00020e921d6c3f5004e29ac1d2c49915750e26282890686df101c0bd435787f20ee212cc0f501fa29b41be82588697112c462432d95f205ea169c54f02b507f63f58942836f12f42ca84c081ef016c2818595097900de23a803710b211742bd80f70a1611d401b885900de150207bc475006e2164037843080f704046f4403780ea040403a8037020636a201bc4750c4200dc0348a2f07120fba01bc07505a600dc4ae8475145e001c0db83d90c420f4c217403785a601d423a80370efe257201bc03700ea12bc03d859b0ac615e42bf85cf08ea0b9203dc4750c4206dc07b800700f610cc215844b08ea188403f807b03fa05ec1eb84fd07590b9608e834b022d0b5e0808db885a700dc310847500ea12bc1d080f70a6a0b4c00383d907be13a42e788e305ca1fbc080832d199e36d40198da505ae1a7a172c2d308ea00dc3108075095e0e8407b8535000e0f641ef85cf11c614e4217843902020cb42598ccf074a1f2c7a282d71b4a0b0c1728da706ae225c6d985e71b6d0b965d08f9085af1f2c7a2836f045a296c6d342d3820601d207bc075095e00dc23a8621036e0f5c0038613145e10cc2bd845e80eb11d4310807507420b4c517842f000e01a41ec81b70942149407b8581050103de23a82d310b203dc41c839d08ea0b4c51786210bae10bc00383d9094206dc034885900ea03dc1d0803705ca15542f0845f0f3216d416b42e580ea03dc23a82d3145e01a4310842f000e0f6425083df08720e842e7845f13a2162445e82af02390b4e1728621073a3e7c16942f18c221c9a169c2e5006e14ac07b8007036e166c2b185c108ea01bc310839d0bae177416982d789220b5a043c445010d0b5e4a082d685cb00dc295807501ee001c0db847507b20f7c03780690c42186c17886570c9a0b942488721055a250419042f1833e0bc4687855b06c10bc6178822d06c1067e67e8e910b32)) (q (ReplayFast.packedGroup 6 0x2b7425780e1016615d415d82d707a2198c2e743d185ae150c2f9839b1f6a10f40a0834782020f4215dc5d90576150c7da8623087a1054005888709860d1c36642bb869e08a411c82bb19e515d62ba80b28b9f17c473145758aea173c30a81010c35198e26284148c3736d43318da88c2b39fc303c43d028115d62a182d68ad315d402f827b0ad217ac72c45699cae38942b485f11ca515a61cf80b30a06016c24a84bd019a2e5c59c85690b721a9434f45758aea18542ba827b00be181c14c80b3073e186c33d85e51f6919ee1cf89451f69181e2f58e2c8aeb02cc13d805f0cf638ac2ba85348577019c2ec86c70c460b8c11283b305760c4c34488710e1515d673b839b0d42393421e86af1ce61bec7da86e11952009c2ba8821025a181c4a846e183aa1b6467686db8fbe1b2236cc2390db20682364c06705c6147c29081548d5f0e6c56346a1845e0d3c73986638df6198a33dc27b00be1a8433d86af0d911b2e1cf8ac68d930e7c059843d0be2399c7da86230bb2398c37d8511104218e4114823919d2019c171851f12660892357c503073e130425e80cd172e2ce42dc86a581ca3ed2350c67b0d42186c059467d87b6392233dc0b308ca18c22e7c5a9058e12b43a182dd10110a6628184c1097a03345cb887b11e62ce42dc8027083509ee14c827b09690a8e493843a84f709ec263827b0532017c56e80b30736173c7e885e507363f4418f884f05561c6415145cf8736173c338c5e51f59173e2f58e4f0cc610f411786f90b521ef432044c78be217ac73044178bd6291213dc05f05322b7405984c704f6105c2f88e63087a050429c831f0101105e2ec83ac84f71b542f88bcb178e3924117834f1cc6131420b827a898f0e6c02f80b3098e16644418591087a198c0a086f90a7219022c8c1011b691416117834e898f189c18f8159098d0a6614c8615053214145b589450bc9157e27782a3109d141602f829916d6140c25e85e50cf6164214cc6d500be02cc2e782991cae38ac5e98bd71ce612247268627063e131e15587191665122621e827b1ff63d8c7a483a70abe109426384c90912163c53442998b9e017c282867d16d6174c3388298853f174c427865b0d5a07e214cc0b30ba6186c7238e53045e02cc1cf83430e321e7c3798539060a085c3d1879b1ec63dd42138299053d186e1ed861a8cfb19f402f46a188ca02ca34fc4651c8e328c6a3869b845e096c3c2467d80b6154c43e802b000e23a428187191f62164414986c90b7914162f98b6b0a0a18c2338c7190cb70d0c4e346318be2389a2e7c6a70b3214d62f88e5e869f10f41a784c30e1240e437c82af0e850eb6352884e864708bc3c2405f80be0c8c2e78e428647017c29a88d91c79017e19185ef00be1834201432d81fa137451c8027075a190c27f88f90659183626d85d189ba196c7d344db81fa13747d38395097a13fc2b2435787f2176c1c384db06ae2ae43dd83be8607289c022830316e914d645c805e86470c8c284c5ef0c6112ee2f38e70896302b46d44421897e12f437385d088071ba473a43239526017a17cc5e71c5901060208aec85e71b94317405f80be1baa14cc22f084a2adc22184ba80bf0a64059805f05e619f4721863107363a042a1843d082a050426182f91cf90bce179805e85f3176425685a9058e056434783590c4620220e0c43f14ad017e14c805f1c62390c73a81c10be239920e0ce430c620be472880b31c8610f4311839f1d02056473e86fb06460b3c0fe81c1195a009c2ba882112a204b411c8cf0838307543c68791156e24040e0822919e2095c28443238c460aa415682af0fda1b6c678822900ce0b8c11182b9066d0be61ed80b280bf17bc2e785ef1c7a0a6421083230d5e188c1cf81590bae390417c8ca1004e100c29a812d00bd0be672286fb016610f43118e21006212c43e5881310ae254431982290472195c671806705c6147c00b83b3044a1ddc0aa83050d960be4370861d0e1e3fcc32644b1806202cc21e8f49074e130c1ef84b1097e12f43dc87e10b3635143a6856511a6082467143238bde38f421082991c4219c4059843d073e391415482ad055e0c4c407862302b2390437d86db0fda29741148ce3072a019c17184550eee0cdc19182ff0c1919c6722839f05520ab415783050d421a6c31181591c821bec33886e110ae20d2333c4bf0cb723ac25e4607847233b2258c4b10165173e2f38e3e884302cc2f787051c410a662e7829915fe396a14cc5cf0cb60a64179c5ef11b10a662e7865b0166181c2e7869f05320bcc2f286a485e717bc333429981661c5c09ac6a50c4e0c7c15582af05e61a0c15182c1026a0d9421481550a72088414c82290ca20694230878b1ec6108238bc0b30bde1c1671e86ef87b638d230ac5eb1ce1173e30386150b9e1bae72d85ef1c6d173e2e786e9820236da2e7c0b3087a02b437485cf0bde390426281411e9214e43e6881d129e1a92374c0ad0bb21a942e746b7820236b234fc5ef1c41185636a80b30d3e2f8c5f38e311cb639d41cf84f31cfa185433b8e508d3f02cc34f8e570cee162a357c5ed1c710f6e21e83da8d4b1a947e846a78bb22daa352c00b01811a7e059869f0bde38f421e86771c6a0f6e11788f10e7e15ac21242ef80560bbc1ed469f9c5618bc33bc6e5063e0a743d946078c0e) (q (ReplayFast.packedGroup 6 0x100a07dc057007e03ec42085e7148903ee06f803f00ae00b407d41438c7a2ad207dc4db079a12ea020c3570081037e06f80b30dd2040425840df807e037c54985ed01f317a473d40df81be02cc73280ad1c91037e02b803f005a023406f8e4c811b00b4042c01f09ba066c08388b7065a0234323403f81f2015c10d81e302860f2404280f9095e015c16f88ef05520ab44a0800700020094014832110620df41f587b50d620d5401f88c70a4e0e5c363845501f6139c053871e83c7022407c4143810a03e402b81010fe223ba07cc08501f217b437440f9810a0be435b8085096a015c05980f903c609840a141e3810a03e402b8213016600b41cd862304da023c2cb815901d20b6c1ee81ef0b22193c18984c50cae088421e81e2842702cc08083111b5107b601687b90c160bc441540f9810a015c10983470c4e0c7c7ee82ab04da1a6411080f903da0a521a3c39b0be602cc18f884f1fa20aac06082af00ce0d1c2628101087a1de4667421380ae02cc1ad81438426179c0a1435b80ae3f740168ad701ce0b5445b815485f32b74042c08505f2395c1bc80571c560d6c73880b31c9a0e042f48e5e87030c44715435b8166086c72682df0bea32a41ad8e5f07ce0b7c21e822f13963d021adc2df005a0e0439a844086870b7c4778253055a00941f5832085f3015c042821b05f20d0c0428e471c4a015c16f8253055a20dc190835b12b614f21a1c2f9010a0d0c02b82df11de094c156802507d6086c19043eb86f60df41ad820d0a790d0e042834306f3086c02b434385f2021402b834306f2015c1cf82df0b2623bc1298105055a17d415780011062140419086b106b61ae4363853d03a618240d185d70f161e243098ffb103a130c2b7867319550de607b867d01650d0e02b80f71c4e015c1cf80b305be23bc1298105055a17d40008029106213a42808321193e350c358835b07ce118c29e86090bae1f4c261861285f30214044c56100ad02160428089097639d2044c08501120be473d83430bd239921a1c0b31c62015c130814285f30214244808501c2021404482f884c300b413086230b2e023c1368b3b05e20f7432742f98166015c17c81b70bce00b410982618c4619fa09ac2db05aa00b41368597126e122a044c057011238c472d80b307b60de4728813506850226042805701121b942f286e50c4e23a418f84ef109e3f742af8563000e1a0c13083fc811302141cf86710166015c044894507d5022631780890913179c72c44238a16158c2de881488430b1c26f84f681130c4404443eb873e175c26f842084270c4472741f588c20faa0c5c26d039a062c11040e18bda179c73040898bce393a042c0850b3202140448e5b0bda394a044c0850112038402b80b30426399421e83db1ca205f46a68a350fc21f1c3998cad004a07d42cb4213842602cc244839f0cce130c2f6843d1e921f2c3f288130c46056473184230df611843198657034d12262f68e668427177c059408581c2015c05980851cae0c44726802d042609b42cb817d00ce1b0c0e98d4b19da0ec46544311805a0c42042c08500ad0596016839b04da165c311864f0c0a175a042c21f010a00b40db88bb15ae18ac16a82db075e05940aa4089811216642e786d501c2015c059858b17c62f9c72d8e7d09120d0c728458b81c2173c0448057016618541a1858a8c2b015c05985df06871b94313834311d20c7c4278fdd0cb6001c13683fd91fe0ff22efc5ed0cf9173e04486a70b3339d42bac5ed1cbd02260708057005a166418a8e57010a037c6548e4d0112352c109859700ce074c1d88cec87fb24e42cb43158a7600b47ee88bb05aa0ed456b819705e70c540aa4143805a396c1888e5081c338c471583fd05e6389405980e11c66015c01687ad087a15d4047826d0c460f740b7864f08c2195c0a1457580ae389404280b3087a038471987ad0c56082426c8459049e1cb425f860114290ff67158e3105e6015c10fc1b709fe14ec016821e85df05ec1fe82ee81c338c402b80b301c20bce2f68e2681c338c40568e2305e600b4073829d116e0b540f7859680af038446c805689cb0c14362413f842e017e3d086c480af015c0708e3d117238fc20b80e100be015c09f8e3d053f22e42b4405781c204fc02f805711b238f420b85f30531015e07088d901c238fc7108e37027e391402f8e3d053e1b2c72086fb016610f41cf8fb50fbe1444364882100ae338a14fc0e11c420a7c71b413f827e038446c413f81c204fc02f8e3d09ca38f4246841689cb0384710813f00be38dc14f88e9000e21f420bc5e91c710a7e37780b2827f038446c80e11c7e38f402f80e11c4202cc09f88b91c6d04fe1cf83db1c6a189c7e88159053d038609f841701c10b5e2ef84e5058e16a43a488090d1d038609f80e100be17ac2638e7100820b5a006c015001915a6020850300b612f42688415172d13f628183d0882b167c1e343d189fa12f216bc50300b612f426883c70b3e13f45cb42bb8bbe168209fc2bb0be21adc02f80e1057602cc54982d70a8604fc1fc88730bb604046da801f0fbe2cbc05b81b50872130c35c84250df61e4c33742bb81c2176c1cc85f1117238ac72f887307f232a43dc81d51a963ed4726827b845e20ec0d0413f90e60fe409f40e181c2105c2b440e18ad212d42b4827b00be) (ReplayFast.packedGroup 6 0x70c230835104ae087c0a141c3805a22ec07b83dd036e13e410f818b03850d6e07f8dcc854f107401f83cf07520a9c23088f10a7d0a9e20e803f005a0f3c1ec82a707f60d6a1d4c0ff1c350d6e188835a854f00b445d82d505b620540aa83d9083a00fc1e780f7054e095c30683df079e06dc27c841d0836170445784bf09860afc155830504321e8c7fd83a906b50f3e01680f711760f740db84f9078b087c0c581c3079e050c322892082870f3c34c82970c0a050a14bc5fb0c9d070e01683d90386180c3088ab50c7e07320e1c02d107a19340e185d30c2d09c607f8dba812303fc6ec404d87360f1424087b900d609c40158aa501a6088c253804d01220a5a060c46f157501d60608075081303fc01f414f91e21092060c5f10812030400682a30182053a204c0c10749100e1fd87b887d717bc2f58f2c85df13fc177439387363d7a0edcf11020237e2060ca930181064e3d1878b0d5503062f8800d0182064c015809f09f213fc1da8b0702f5064e060800d00561fdc24087b90876180c1c981930a19030603a803f018200341f5886503b50fae1f5807507fb098401f415182a21e6a044c0890ad60ff2060c00d00ea00fc1f580c10bde03fc3fb87951c090ffe07f8e0a87fb1dbc3f087eb1eea1cf435543eb80ea0efe081803e87630d3c6cb43818202381a006c075001a00fa0cdcf850b0d01763d8830e801b17c402e800d01fe17ac69d400d801a01d402e8515152606f41bc819b01fe34cc1ed8d30850f01543a084210b520b1c2e5419b81fe34da0ccc28711e5020626e819b08a2066202ec5f101fe0174006807501020e0421d842109fa0e962f585ef1c310e0607f814f010303fc45c838103aa0e941d88b6b073e13cc45c81bd116e0a741df825b07d60b3c040878e87d70aa415682af060a068c7c08218877f06f41bc8de108ca17bc6f643b1873e075445c81bd005e37c41d883db19b204b46f143a581fe06f46fc83790d3637921c0c0ff037a326c64c8379192e0f6c64a4081860a02043d9437991d224b433b42f986f2378213dc61f0e321274233405d8be20172100c0ff1bf9017602e82010019078e01381e28403009c58381e38c86027c27f83fe80bb01740ebc0ff029f17ac6fe405d801a2db400681bd029e075c0a7800d0022189c0de88e909de0c7c42783a5116e001c0338b3306ca1ecc10086a90d5a103c02e840d1209053e03a800d029e256424a84f9160e16f20a7c14f03b71da41ed82f883af12542818676829f030424a850301fe17bc705414b81fe3792060c0ff1bf102fe439840b038a3c5a040c7190c3e0204379857d0e1902f612d80bd0eaa02fc0a4814b1f1502f63ce87e3029e3e42006c5f10019003e2ed83be801b040c1a980750206003419880c104c2075c07f8de704f6096c07f81d303aa327400789590a36118406d80bd0eaa1e743f18219029f053c21341d781fe3812006c07503c6040c0068d811b1633340ed8c8b004e0fec4398d9503ae287c3c583d91ec6118441f41db999a08e422181d5090e076c6b9400d8206078c03a8381152600341abc5eb1a4100361cc8239079a110c02481db00e20d5c013800c83b7189c18f82ab055e06943c581db18d10f362f58f2687032a4c2f58f1486d706f40ea84d483c72244446810301fe336c07f81031a7201d408180ff03c63812172c5e50875078e21f82390092327401386fd0d3a01c43c6831f1015076e29c814f0296051437b86f506d60b94488407583b6078c03a863083b717c40ed422181fe371a0edc07503b6078e110886d03c60e041e64075870201d21e6c0750a69012611c8049120108861c081e3044218941e685f10fe60faa1e6ce570bd629d4738422183c60e041e685f107fa088403a8ce8844308b42ae84bf098608821fec0751cbd0f362f881e307020ff43fc83cc87fb219c72643eb806e394a1e6c0371c910e062f88381006e1ada1c0c4af07010e5e21c808a8703078c081832486f30d1c699435b81fe37d21abc5eb19810cc607f833083c717c40f1405d80ba1ea430e41e38206078a1a3c25b0b0d0d0e2f787c8867f16e422f42ff898212fc291850f0b6a1c6c4ec41e383c600dc130c0ff1bf5078e1ce862503c6056453a80370ff2098417cc0ff1bc5098643687f90d6615740de82610f3e237a130c3bb098615742f7879f1dfe0886222873e83c717ac01b8f150b9a24d41dd40fb80d609c43bb40c1909e019c0604089845a10fc39f4057806a01542d4833d0fe900fe02b803f0436022207cc20d039500fe13081e3007e03ec07c8e6481f717b4110403f807e03ec13085d0852b1c9419f426183c6015c04480fb04c1088635b8e5e83c700fc425808883171b3c79d82ff055103ee044805701bf213c06080070c4e0c7c42782db03160aaa044c2210166084c04481e301be00fc02b80fb020236b414a82f18bd236ca14acdb90a860b7c2578a75056208bc6da8837027d03ee11082130112078c06f803f00ae03ec72f82950bd239c214ac2df14ea147416f87c3045e0ab41548305066e27040e9853c8443037c48b80568427015c01f80df011236a407d86ec8113022406f41e381be00fc02b8da50ac2102407dc8b90685037e07d80df0dd217b435b40df81f6037c01f81e30ba239d20f1c0fb01be00fc2e8857481f7037c01f80fb09b6))))) (q (q (q (ReplayFast.packedGroup 6 0x155426c8b0504b215fc00186468197032c0428ba8819700dc06540cf845e038a065c0cb019e102404283db1ba9033e20483d31be9032e00687290bce3ad2060c5ef001a18b40608085006e179c76640c1801a046404287b907be078c582853901963d9c06040cb9d5e053c74140c19a020f6c67a40938032192a046c5f9019d020600f808106a10216394800c80b700ac060400d806e003446a808d00b60a6404283ea811b0234049800d010a0de47054093810a010202dc085011a016c04982991d9d024e046808501ee0104705405b811a003404283790c3e3b3c016858d00b5023604280410875016e016882d0269010607f80b2801b003403f8041001a0214046848d1d450106006807f00b601d40068085053e01041f5408d8bde016e006807f00b6021401f808d091a3b3a046c07f005a23bc1ff407f80fe092c4a684c080b7016c26d800c80b7016c04284090751016e349800d005a22ec04683dd036a021422040418082024a006c037010a00342048dc2801b02140658d7b001a052c6b181b70bde3644281805b069212f424a8d710af232241178ab70f163fec20641b7810a13c40a5c085005a23bc0db88bb1b2212440da85e71b19003604280cb001a00b445d8fdd05aa0bcc04280cb05ca0032065c085084611942378489091611b401f80cb0692119a065c3c90296096c07f87951c1a07e45cd80ca88db0214236448b9e063aec2818349092a3b7434d8cb68913108c01f829907fd11f62f58f0088df119404285ef08db00fc07f8dd488cb021401688ef08ca119e2048e0a88cb0214211802d117606dc24881b50883102421dc5e71c0d108e01f843b005a22ec7ee82d505ca0bce3158ad70aa60bca172c2e5005a190c21188ba887703fc1d4441b8bd63bb21ecc5310c2d0ea66e180751ba900366b1800d1aa90a1e0cc802d12ae091a072cacf02260b0c583829d055213bc0b380e5040a21dc195900f16520b8202bc28700ad0d4658384dd1f4e12f4323871f09f22a8c1c18fba81cb0b0c00e8701055102160728351010a0de61cd861f035e106a042c35101ca02145b585dd033a17bc1bc837f81fe0e921bcc5eb0b750d46072841d06a2235414c435181ca02140de819985860acc00e82a906b20b841c1890d100e06cc190801d0586065612187dc829306e42d881ba81cb0524042807501ca106c11a40e5829202140de8379032a2dac281805b033212f423684d301c9065620e803f00ea03fc1a88dca829305240ca841d05310be62f58ee0832b052417c819505820dfc6df42f98292065443e8027010a1074160834906fe378417c8c970f360754117868086ff11940a443498a060e6c7da80cd0331052602b814883f303341d441498292107426d40938606024c53a83f9000218f41ec4149810a0b040a485ef1bed052604281f909fe17bc21e841d1c3a387c37d803f030e15242888f5b10b6130c36284bf029218042b2839513410b0620e8408846b17bc2f58eac8333016c28184bd0af20662049c303016e024c32e823481270c0c32e8092843f1bec4a84091835621e40aa408586fe06dc27c802d1176087c042842301ee00b445d81b709f230a416a82db07ba02441c282c1105e0aac19e891d0d16174c26b8348812303dc016880f02aa122c343881509ae16f2042c37f005a22ec16a82db043e0e6c0488fad010a179409ac9ef0a9d02461bf802d11760b5416d8441026a10741bf80f7012200fc07f860d07a504d61cd837f005a22ec07b813505aa0b6c21d844193de055415e84ed0e76091a21dc41d06fe03dc048803f01fe179c6f683111b95109e0aa826512790f4e2f38df686ff087c1e9837f0837140c25e839b0c3e3eb427e8f9f1269103e07f8dda881b12f41d484d30b790f4e10f841d05320dfe1bf85e7079d0a9e1538e44879f390c1e2c0ff1bb90ea625e85b307ad0dfe10f8b7e853315a414c436b840a0b8210fc8d5043d0c5621f863a843f17cc0488315043d0d460568dbc843f17cc0488a9306a203fc6dd8379043e0d6a1a8c41d007d0d262de864c8687188c1e942938e320a4a180c19d06d5015e210805685af20a416b41ef85ea07ba16cc20f09650a3e189893285130b6428e4079851e01e20f0c28903c10bbe18084f481cb0dfc072417782ee1c5211ac4d1114d025e2c48096818b000406242218be20d0a109c629128d064624d8634806b108401a407f888e01fa03ac19d00e903462e380d0828713e4177404d8c460132049ca9b1f460d24000847d012602da048c143083a06441098091007d084e20e839f005a03dc45d81350442084a09ac623026a175a110c0ff1bd1064645c83cf083a0d4411081910a06130406683d70a720f7c7b44221883a08820c8c35102860f3c20e803f06b6188c29680ff172a377c5c88ddd1bb6152421e86fb1ed210947ad85170fc21f9c264881b0ece254431986df046a124c09d871103210d6e07f8dce86a30f3c20e84091ba10a9e07f8dde836b00b445d853b01ee0f140db4143828606d474382a711e203f45308fa6854f050c0da8e8707b63afa0dac143083a06d4110c4091b7506d620e8143007e06d40668fa3043d06d627c850307b629e4020887307f2062c0da890d1049087e1ed8a78829f22040a741c391e2109a0a1c41d007e0a9c11081b7005a22ec1ad80f707ba) (ReplayFast.packedGroup 6 0x37e40568e03007e00342a4830d149e04fc66c842d1bfd06b60068e0102e2176c0ef40e1801a0e7c06f821b04da188c7018e01040e07242eb8dad1bf21b242a48cd901c237c42f3876f1bfa1f84361874d11a63262070c84b03bd031604580e1035a03120e5c2df055a1584129859302e20c8447682730f6a1ac423a853c818b0384045800d0396031420441ad866e00340d641cb81be158477440c5818a086c10340e1858203820e3c2db05aa071c48a815481c3022c0f9828101c210220e4c90d071d038607f8295001a399c310839f045e03840fc86fb039221a40e5882304ba32920e4c00d1cce18841cf882719d20e44289818f002e14e40ec813f100a134c182811b097a0ab415c82bf09220b6c0e4851902a90a56349820701890a060458409001a05c407f8e530bb60382103c211052a1bfa0f9c6930812059630f800d0aba0eec43687310fe61d9440c85230b6a16e4140412b801a380a073c00d1c010316006808f81fe3922045c12b0116081c69c408b82560314045808f01ce081c7098e0512960c7464e40e78bda023e095808f01ce3c6416f821b07d63b8a073c12b011e031404580e70812384c10d81f281cf00b44778f28811f04ac1038dfb018a04ac07382071c0a023c045812b03e5023e01686930256023c1ee85e702ca383a134c82310d107ce1888de681cf031409581f3015a039a103c0c50811039e06f8ee301ce0b540168fdd01be22dc0aa8ad7053107ce78880e705aa3f7401688b702aa2b5c2f38f2683c717b469f412b877e0316062812b05e2078c19b8e1283c704ac19b80c505e223d20e5c44506a104ae06281e305e20ed441c806f04d209b410d80bb052a04ac0e5828903e6081a1dac56101be3bc2178c0c50bda078a14ac26d00de17f4134862105aa055414a817083c700dc13041599a62086c69f40c5818a05642f6810302020cdc6db4159818a078c045810102b213142f682f11bde37b416f894b0552325415783070add0bc610d884882b318841ce81031b6a056417842b18c4200dc1ce8dff02b2077a0fcc0e102b2398a0f1c0c50ac2040408180c98bda36da062c03706fd022e04580c9018a078c16f821b1dbe055e1da82a8818b031416f808b04360aa415682af060a055c44940c58116032408085ed1bed022e06280c9011607e41e4814d05620cde16f83ea856317a477741f9819203140fc80c9018a17b447a42898bda17a4799408b8792086c06f808b007e086c07f81f8829b0b7c2ed8a7505121f0c15888ef00020aa41568941066e055429e835f0f6a1ac40a6860f0ada194a1f5c593076b0ab4157830502ad031606480c5076a0efa1ecc5e91c0d0f4e2f68dec876b0ed431082df05520abc156830502ae29d408083cb8bd237a21dac2510399031610d80c90792037c062429f9fba22dc45d82d5084d022e037808a84ab040469940c981920984064837e83bf179c6fe41a79dd2179c77240c5818a001c1df808b84da188c1138319017617f404582550e4a1f040ef81a6818b03141df40c9805a23bc14f80c9001e0ea601b838d881237ca064c29f006e03242048e12819303242f38e0e819300dc204400f805a0fe440f887507f20ed401b85bf11a20324007429f806e0efa0c6c29f13ba179c0c6437f82061ada1bcc5ed1b950d2638c8349097d0786222808703c216aa1a8c22f01d21d4c4f443498c82160c40b432d8a920c3409f4327831e027e04f8390864b123c1938868863b118c1f3899485e7174c2d040c580de0312096c39f02590b964028fba818b188c1368597011e02ec3ab8226811703043148069073a1134485844b0942022c062859d10b90a7e78a85e71e310976012891a84b30f2c0fe424b8bda17a475641ed873e056203cc1ed02fa096403c856104ba092c77142998bce3bba12ec25900f2012c2b0803f01fe0974709426184c2397a12ec0ad1c09053e2f685e91de903a6117863880f305f412c804b007e223c12c804b007e097401482750ebe20ac0e980e905b601e44b1814f12c10a1e190826b86760caa12ec259009603b6192803e80f3019400b80ed00f2055415f889884b3012c1df424b8bda3bc20fcc5ed1c25078e2f68f08839b04040dac5e90fd106b607f8e64831b040c73240d387b21862025c31d00da11ec13a81290052034c02581cc8173009405c41439d1e08cc67d40c180de007c26e8107086a3e9c3c085571216030209ac7d70fd61f440d641199d5604046e6410f900a134c15c84b681fb2a9c74c40f78202370a072c1011b95030622e871f100a0d2a04fc1d909a60f0a044caf31e6617ac76a4085846a3a1c2f38e8881030bbc087407f81fe375a006c00d005621f4006802b010a063403f832d01fa3e9c040890e810b0214006802b013e050c27f8135010a18b40064085801a01340728085001a00ac04484770c9203dc135408983c606d4060800d0aaa1ca40444085801a0e6c042806d0301021606081b5001a0464042808903c70dfc01f41b781fe37b2044ce891d6e342c04480371d9d06d60608f0d010a17ac760414f861a0e32072c00d00560e6c12e80e5050d0306006802b0736030412e8287001a00ac1cd80c104ba039600e80e4829720b416d8090819715241868a4e8183003402685ef0182003401580cb013e13fc0a18135890203de2e0800d0056)) (q (ReplayFast.packedGroup 6 0x150c37d844304721cda024c0b7010a011416b83bf0ab6038c1fd87b90091038e18081a10f161e1c7b188130bd63c9c79a8d210886038a06ec5eb1ddd02de05b801f0e5e012616b8045079206f42f580891e4e01246ca40b7803e1cbc0228159008a02dc2f58380816f17ac02282d7079201241524045837a007c05b84e309c20fe40e28965008a025e1bd83830572210a022cbc510e6059406e840509463e8c0228a270d76025c329416590e60fe42ed83030d9e230a0acc101074902161a2808482af37f40808f14804707fc20580230569053e2f585f11e2905362f785f11b0d04162f7810482871d8c03140fd8bd617c474d4085810a17c407e4085801e007c042811980d60e4a042c00f12ca06f4042800f0806003c00f802b0a66151c01f872f05ae1f7c02d854b092e05ec1f883a11f76045c2c488cf0232116c186814d028604fc750414d949e040c1ea41358852194a093c5e3003e0b0c2d6809305de211c18c82aa823f17ac2f88f20821f17ac01b8eec820b17c479240f98706043a076c3a11101039600683ee81a3053c0d340bf801a1d92048c82d0121025e00382788117003440c407b894a025a03cc079000d017e2e080d08093003c02f804900f63bba024c049011604042548ee2811732544398de28093007c05f8ee307f22f1405b84390b02138402485bd0116343a05fc01f0202378c1fc8bc5016e10e42c084e1009216f466a808b87ae11441c4405f8fbe107412d822f068e066c3d1879b055e3d8c7ba881b05560aa455b81a1060a074c04580bf00be1024707405f8a86040402f8e1681c703a421286fb0a863cc205fc01f017e10e45e2810913c632ea05fc0e9084a1bec2a180bf1985022e0458f3501c3040470d408b803e022c32b865f0b560a0c21c81090655022e2ed8a270c32102c65e403b84261a1429c84e4801f00ec007808b1d32038401b8e9c81c300ec045841d01d9017e02f8f9081bf1b6c7da408b811610741df40dd8b7a0e247d140db963e3e5c434408b81ee003c04540c98bb6049a062c39f0c42175c06283c30b8e111c1fb40c589a20edc1fb40b988f2216201dc00f001a12bc19780dc804b0e7c7d6861f0aba0eec1a482370c81003e2f88bb1000f0094003803b001e245c07e80070076003c0128917029a0324003800f122e053401285e902023a9a01dc00d000e009401d80b9018a036c74640b9843602e206dc0c501bd00ee00384af004a083c05c803b000e083c05c800d004a036c19740b985be164c12988ef039602e206dc007004a0b04020862114ea092a064c5e91b8d00ee1bc80dc800f0324012800701ba00940648931000e009401d4007804a001c1bc8025000e036a06fc5ed1d25036e07f852a800f009426580c9004a001c06d80dd9b8a00346e040db800e0324012893100770034197400785be0324012821b035a37146df8dbd11de252c15681cb000e000464983051b860f9c23181350e961cf410c821704ae08a429e81d30076036c06e8cd11562029a064c02501922b6408080df0ac20b7c6df8dcd12960aa464982af07ce03846e181710bd2113c26283070f490386231854304c5037e08089171b81032601280e5077e17b4012808b806e2a9a007c02501163aa400780250bda3a62045c02501ca003c08085ed004a3702007c025001e022c75485e71d4d022e01280e5004a003c08085e71b8d009601280c90ac2086c04581cb05be0ab418288ef0002164c0e882af1296094c349800d020a20c4190803f0a021ac41bd837d04e614f40e9820d0c1e093432981a3090a126424f8787014e3d14255821701fe0562064c0df004a022c00680c881bf037c01285ed0a99037e0458025001a0db2064c1e31a69031606f820701be077a012c02505be055c07140b9855a23b408280e10d610096071808b018a009405c80c90bda382c1ed8df6819305c431081650192003407c85d90bda387c70e830d045e04fc29c83910eca20642178b0500d20cfa05cc02501c6022c06280b90c1a02e45b588291526047c29c83d908c6070a08fc00d0eca1c6c37840b982e2176c0da40258116061c07180c5004a102407f817102ca083c0de811f006202e417d85a7084217943618257042a1e6c7ba81a5155a0b9c2f681e11cb5047e31080f90bb217b472d8e81195a39f41f386fb064a33c4034818f04120e440ec87070b8a20144cb811f120503e621085e4804b10240b885db0c42072407c80250b1a257c15f842681f3022c0b885db0fe6038c10781f3055a2504190837b06fa09cc07c41f381161fcc0e482bf05aa0b6c310815504ca137400f84bd086a191c24881670c9e01a422686788393022c3f980e3041e0aac15482db06420cec7b940e381160314071894b0436072c0e48de5192a07cc18e8de083e7086c45c83ca8393038c0d6c21b03961022071c08b018a038c0d681c907a6077e006826d0c46077c47584bd019a2e5c2cf816e83bf003426085c90ec907260d680e3018a081c1e941ad8812038c10380c501fe17b472840e38116031406f8165007e03fc1e940e1870e22e440040c58116003406280e11bc60cdc062808b001a03846f181ad1be2038c1ed8df881c7003470081651b5a380c158830d045e04fc37d80e30a7219b43cd84bf0d2a2044261866e835b022c00680c51c0203846f1822f035a) (ReplayFast.packedGroup 6 0x67c04385eb018d01f6078821e809317c41bf8049023a17c4079807d04c217bc0348107016f03fc700407d8bd601f43328035024d01f603a807d1e2e3c6c68c84450df6036c054c1bf0db101f62f78075037a01f446f81051e46041c1168193061a1d4409f814506ed01f6054825b016e050407f807d19b102de054825b00ea0484008814101fe3364701822d061a1b0415780b6828301d46748e631cce08b410a879b103606a2090cc9901fe3292054c3a1024200c40ea8075041e02a43df8d49061a3622090c14101fe32640908d34828332940908d48824f141c0b841078bde3992024c0f3023a17c4083804903b5041e01983bf01e617c408e81070bde0f6c0a785051e31041e02481db0092041c08081270cc637fa093c0751c05041e03a8f1b045e10f40838e5e824b08bc55b86d7043d047e11689c2809300cc1ed8048823b17c4019823081370b4c2664035895a00d404d874100220eba01ac5a9058e00d426f87aa81e701142f8876880d301a407940f5849a0d5427540f38c420c9a054c7df00da1c4c01981bd0c42013c23d8129013e15442e384a51f7602a412780f506ba080c000827701e61c7a086c7070c022c12079c4d309b205ec0798155057e0aac5ec832a81e7099c33080f3054104262f585f11bf903c628888208173155c05c405b856e081415440238046016a06ec5e3113d02a6310804f025211ec133857b0306194204cc4710109024e0c58a8705d900f601e8696810b099c39c80d480ef0c6c15683650c3e049202dc1ff00ee1b4c205810902be02640864033803a00cc00682c30566044c2ee82210616016c049831301e20a3a02dc2c30066044c2ee800d04420c2c2f580450be23bf415982a906b20b3c182839f00b600740de8085016e346c1228051036628ac0e9878f0d4501562f080dd015219d402a40dd81ba015602a87f509be0b3434740b3873e3ed2017c00d005d02a600e82cd029202ca019c1bd00660b0c087823d01520aac1548319051e0b82087c01d0586024c15582a906261f7417b80e28183007416180930cea030407140938126090c033851f0ba617740d983b304460aa417a88e1127d03c611e80e381e21f72060c01d05920bbc0dc40a9803a0e0c09b819503f500f62db859b082900ce019803d0bd617c401b88d51e290146161801d05561e0c3ef82dd050d00f60198037018100ce00e803300b6007402281bd007a044c2ee82c305520aac1ac8321070a0e0c124816107d206cc142852f0416139c02885810151038621e86c50f9e109206ec01d059609240dd403d80b6011408985dd01ba043c08e843d007a0d5c07085430c0e17ac69340e18bd634a201ec5dd00b600f407185eb019639c201ec0e10a8600f47b381410bd617c43f583df1e3a1cf43dc823314b63672070c05b0bd6038208ec5dd023a17ac68f411d8bba0f342ee805b033a17ac20f8431098a11143a38868821f011402d811301ba1774087811d0bd63c1208ec5dd008a04742f58d16823b177402d8045023a17ac78584430df600f44318854823b17ac787410f8bba011423e40dd8bba0be406e85dd083610f42ee810f0a8605042f58744821f17ac77b4107861a15244ef40b7888a02da078c6dd065502de119815107d9016e02d81130bba17c400685eb01e102ce26f85fe811300346fc405b82261774159831f060a0b0c15480b3033a06f42f585f1011239c477785c300b6383c05b8d94816702cc18f82b2816700740de807101820b0c159811305520c6c2ee80b30e5e0a8c1b540b3806e0b0c08985dd055206742f581bd0206142422480b3052613140fa40c18bd617c408985dd13b902de149816908c211fa042c5f10bd623547724071808a257202dc39b0c3e1ee42408fad035e11ca029c71904f6195443f84850b460f1a021cfa70ab22c1c26e84bd0fe6003400f839914560dbc021404789f6065c2388457108a0f02022c04500ea0e641a2800f152603f411a805b02c63eb2022c0450b2a011426e8399097e12f42cd80c1008e014c51582090ac9014e06080450b42176c05b800d007e17ac2f8811f010a346c0658ee4808f030402285a10bb6137425e84bf0b36003402380710b8a014c20c85c10ac9014e02284dd097e12f4060804700a601c2078c201098d01c62cd842b0ac9014e02380450b4202dc06084dd097a176c25f859b05e6007c203819104760dbc2bf82eb022e0afc02980a9049a0dc41468650808f030402280b7037a01c40608045016e137425e84bf0b3618342b285c1008d030602280c1086a0bcc08740c1808a10d426e84bd097e166c00f871f020e20140ec834b01823ef41e040438782010c0788658821f11340508bf4820f0e0c38f816705fa0472038c00d005e01c4083404789ba007c25e8fa709f61404529817b078215fc0388117008e041a060c407088e0f0205bc04509ba007c1cc84bf097a166c05b87630c8e15fc0a18564816f01142d085db001a030401f85f10bd600341004045816e049c02240b7816e043c064c5eb1d8902de02280c9016d043e02280b7019217c401b81d70d6d02de1df80b7066200fa071c5eb1e6902de4258044810b17ac2f88f12808b0d1404280450be217ac1288156810b17c402283bf07f901262048df8808b00dc0228085016e012406e82d70bd6043c77b8ef31a22))) (q (q (ReplayFast.packedGroup 6 0x422031c84b073e3ed4024841d002202bc08f8033026217c400685d9007e03fc08689230fbe018c0958df11bfe10a421e845919b21bec0548a3e809301bc0248067002217c42f780e680df019c00885f10111019e07f8067020e0042033c0110be217bc00680491cc9018e00885f10bde01c4700401f92ce04f448f4011803e004404882db06320ab2018c127001a1612017c1270b09009e26c8b050afe191a011c03d02f6134c40284fb06c614da00fc0f1002300442a080628023009c03388530022007c2ee810300dd007e01181050666040c017801f001638dc67188d7075a1afa011c5e3004600c406040238022040c650802300df17a471f4067803e06741df4063803e018a008c01f0022018e01f8103004f00bc064401180c6043c00e811907361d84013806705860044154823d055621e43b64063805e0402030c23910dd00be0178059801a0472017c01f00760e7c7da85dd007e17b401780df078900be00f803b073e3ed42ee803f0c4607b4082802f14f2007c00580ed003e002c07f8dbb19a6096411c82af09de0a9c31d8863043d00ee2f48b7e805f17a400f884b016637642f18408803f038c030805900de00bc00f800d006a01245c5810511be04dc07f8dd300c201bc07182e9054e17b4659848f10a200ea02cc02f01c601bc0438058805f02e4071806f002e00bc043862900c6134c08b811b0682025411183b3010203e4148409580c6038c04a808080c7018c07140b981c600bc09c806380de02e416883f6805f018c0718061005e04b2071c0e300c20322071c8fd095e038c03c41379c8617b401b8e38818f03fc0638dd8821705b4050c10b1d91007e00f84351f4e0bcc26e85570e3e20141a580a10865049e0938fba80c3188403040c78bd6031a07cc5bf01f1042e2f8810a81fb00cc07e41358b5212b41158079073e00a401a8dab000d04c6057800e824f3ef42948b3a809b01340074121822615242f185e11d72041421e86fb0c761f9c3b384010dc500a6014800682170f240b685e91db1011e25c8046820b103c7204041845e0d9a005c0411ba90026515800b020a002444d4105820a0e7401f85f101fe0e7c1cd888a820b0e7401f839f020a17540f4807880430af41628021100604c415640d38586024e41682a90e76255c16d8244800b04840028093062e003406985f11a91034e090800501260c5c00685f10a29024e003802183d6049a002c121001a0014010814d062d016631480588043054c0034005800a04d418b400582420034003882d021607ac00285dd01a6024c0bc85c5094e104c3be877b00420af40e34135801a0532090c121062e003409182df0bed048e3c180068217001c085814b0d79048600681bd0d45042e090810b062e00ac00685f11add042e003810b0bc20b140ae82ab1fa6048c34640d783d6035a098c36906be079429e4127905a23bc16f85930a7a10dc156836902fe200a092cacf105a3f7409241218242001c5b5829d105a2b3c092c4270175048618b811f806601d400741019ba60404761411d9ba603fc71c4107806600fa071c1ab10f220b4229406181e201bc03040bb905a091c00e878305861b44071406181760184416824080c303c405d826d044e0874395816e80b301bc1c885570d0a0c4c10880590b8e11ac1fb8175094a128c0308049026e1e5c09a405980de0e4402c81d9010308442e2880500c10046008838b026e0202082c0ff11b903ce07981010b5d03ce1fa8db88097012c00340f182fa001a06dc0331d1a01d477540c986e6375a063c5e9006e374a04fc55d001a0bfa043c39f030101c617180670c461f7c1478225044e0aac13781ce809305c4342831300de148431187df013e11ac1a1402b805617bc043804900e2031c06480db01e21a6c26740f1806e03c434d837481e31a6c03a81011a8208bc092834f1a79036e03885eb0d360a92064c049010e00ac06380710bde003406d80c9006e0034078869b1b1503c6006869b00ea366c11781250761036e03885eb001a1a6c6ca40c780e2031c022869b04a9032634d8d98818f00340de804515de0c8a038c071017b00dc07b407180e200dc2f7800d0066031c0648cc51b323ca44ac8461017a00fa064c00d006e00cc064895908c200fc1a980ff01e5032603a8c8b197e331c1178347069e1e6c661881b043d031e00680c880e301c401b800d006601141c6402b809200dc06d8049010e031c01580f103aa1ee41ef8105020208bc4e08a0b047e0c1421e85a91c1104160ea8031001a00cc16c8ab713821e1c1828f45055a085412b8130818f021c06d8049005603c40ea80310bd61ee40638105020e0fe44a94107808a345a063c5eb018e0416116811f1382095c18281310559036e024803701b603de01983be81b701240158087073636ac01585eb01ee041c06d862d001a041479340db801a036a083c00d197e320c082c1c1032503de07b800d0f7218b41fd8f0481ef00346608965197103ce05e8e0481e30e6c6d540db8c5a3482063c00d1a2a25946904087809200dc019800f00560e6c6d580c707920034019800f0f720f7c04380f707920034019800f0f720f7c04389551ece151401f40878066021c74e40c7806617ac063800f001a3a9c4b28e94818f011454f40878066003c057820f19fa10fc7b3897f0b1e) (ReplayFast.packedGroup 6 0x111400080330d66036c03a824f1dce1bec03088b5055e130c08682a9097a04cc3344013808a0002001c02b000300140038001001a3ac402480228003008c0098001000e00340104001800e008c15d8105001200140208001001601f4027806d0a72031409f830d026d000600280070012010401182bb020a004c20e803f00020cb415340018026107401f80070012008c15d861f00ee02b454980150072156401e8029008e1c640c280030002017c0cb403d9a1632cc76c81dd090d00e6003800d0f3e028200ac023152600540148042804f001c0334023800e0024013802300ce0062013c027000e007c02c40278012001c49780188047001c002800d01063ac200cc007001a338c71b801f1c71004e16180070032004c0d88057020a002c0048005001a1b4c06e84590046016c03b8acf0c3e05540fb8039036617140f384710821008e00382a7000a1bec44082ab05520d64190833d067228540118eaf1a06032c71b4023800e00140068023003e08cc7584023801a001c043804b1a0900662ca8009000e001400c800b009e1884094847b1166155c2a8845f0946129402887d906b900660048019002e015c18582e5001a0acc1618113003a1e0c46a81150ba6009c0c48023050611c413383b8803307f439e8019007a007c46a804b8bd2017201ec007000a00347588d0508020fb200cc007001a0474003800d003e237a004c0090b2a0062010ce850bd222e47434019807a0034003811d003200842f68ddc8043008420440498bd222e475a403d808a002200bc007001a2dc47604009807a015c00c8007000a00240f88483009212fc26085a5010a005c07a81990de2044a00bc017073e36ac00c8065000e001405580a70222030c14586550c3e025a024c48303e2005c00c8065000e00142cd859f0ab212f4042809703320a2c07a8758801300241048017007a008402b801900ca001c00680bf0aca01dc45b87b3025e012425e850f0a4a03e40aa82670cf20a5c0434049803202fc003802100ae0024104856500ee1ecc0978185002e00f40328005001a134c0cb847101de0264052835d014e044407a86b5013a021a01ec0210032001c1ca84550b7211c407784a3017e0d742b282770c3e1ecc097864c804300640048007009e04a423d818f0cd6155c0ec801709a603e4323828b00f60d7413b826702d5006603480188037019c71b401980361654010801b00ae00640048005001a0824028830b11aa0b0c0248719159e0624011809902a9008600d80570012001403b80508037008415d801b117200f200dc0470012006c072404789f6134425e401b80360194002847101de114405380f504ce0d72014c2bb0f3e011c1e840218042000401f80af000a00a402580ff0be211a2025c00700d500a601f80070056002c003802b00de09c2010c39f1b55001e04582db00420124046804b000e00a441582750102018c06a829b011201cc36190050ca612443ad8722810302340038275105600a404582db00920b54010839f1f5a0a7c6d58b07116e0b9404081ef02ce000c49a8116811b022c16a82db05860aac04980bb003a09aa045c75f024502262e085b90aca02fa041c0051d5e007c680407381aa036403287fc80bb0014688802b0042342200fc089005608cc0398445003e17a404584c3099212fc25e808d163e0fb4182834d055a020c3a787510f9620841d388690c6e0f8437d870304fe017409d4083869a08cc33287b7010609f4194815b0ee21e9c3d7825f061e02bc05880b50daa1bec3488601134e05dc4d0408d846611143d1879b0ea2206c3db808310d218dc1f98703028d022e2f48089046601cc222801f07560e8c3e5874f1e8a204c3db8083163e0fb443483f3066a0d3437d805c8113007c00285ed1ca200842f88e3480e701cc02b80050bda3be401085f1020901ce22284af0466022403980a301060f8c1f083e50ea21e8c4108b1f10d218dc2b8827f0ff604ea039c089088a007c257807310d220844118ffb0e7a0e9c1f683e30652022a039c3350466111404887b700e602341b04091866a11143a787cb074e02361f1808b8ae6026a039c3350ae601ca044c233088a007c1d583a30f961d3c40987b7010621a419a857700e717a40a383f2803f17b40468089003e008407f8e1e803f0234010808d011601cc1d080051fba08cc2228135160e049445b8049013e059c1278459003d0236045802b079e11140458233011200ac15380730742001407f8b07116e28b40b38049004a116400f85e9049e23546ec408b8be201ac01085ed000a06da044c5f1011210fc2a4841d0daa3d6c26184bd097e032c006806b004223aa044c089011600142f8835a81170c34015807307da1e6c40d88690df600d4082408981fe008404485ed1c15022601081b502e21774025406380c60332010c8ef05be164c0108028810f08840854081811a036203ec00b11660a9a02ac5e116d60152038c06b1c6901be07f802b07b63742035c00506b5019e0158a7880c70034475808a809307c40c240058092188c0088063000a01ac006806f01fa23a453a806680df0044022801100ea019e02b80110066107401f80ff0be2018c00280fb045200346f88e0300fa37fa031c049083a004401985f10bde003403180b7007d018e024841d002200cc00680630812)) (q (ReplayFast.packedGroup 4 0x73414440038002001c002807901ae000403c882d026a225c00e82c300060342002c001000a223c0818004800f001c004c001068a01e2003c005020600040228eb2800b041c71a4003805a024c0184001800217c4002800d0006023c6f140038056000600380090016000c00083db001200040ce803f0006004c01340098006004c003801b000600040038015004a0a9c004862103da041437d822f0026005c00c800f104603fc4348cd2802f01a400ac015000e000400b8003045e002431081ed020a003400f82a70776130c39f844511bd007e0038001000608bc00686fb001e09a446f4017800600041178007001218840f6810510da0a9c37d8137019e0c343cd813f103614e41cb80e8802b005c009c8b90013002400680070239003e000878d0e7a20ca004c00700750006000800f068a0034004800705860aa4159886b010d0026019800700aa00240008005001a0acc089878311aa0c142e980130016007c00a8021054e014c0b98292804300cc0038055020a003407083090241007e019800700aa2354009800b0a721e7c1538549002b001c00684171c7d004e0038069018e0062004c0330007001c00280708003004c0018001006600240028cf7001a3a3400f80451d15004e00085f1001200d400680030012001468680131db6) (q (ReplayFast.packedGroup 3 0xb403c801d105a04d4161802e80070024015800b006e000c000800b000e0044019800d075200dc07b8010801b0044019800d077e00dc005400d8016003400885ef001e00dc000839b01be3ca2007c0110bde00cc1cd841d007e037c0008566801b000400580110066003c01b800d0812336a006c00b001e000401b800d1c0a00dc00880330811003601b8011001a01d42f5803307363ed401f8001087e03cc00988630629004e00080ff01e60ef411c80ea801f004405e800a801b0044019804c8017000400485f104c200242f8837e8013000447e80c8800f0024003804511f9001e00080451c7a0114000807e800b) (ReplayFast.packedGroup 1 0x28001000e000c03c889705861ffc0c640058002000c03c889705861ffc00240078006001c00080d300f1001e00380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32795 : (runProg 6 (evenMask 217) (s32795,get4 s32795 0) p32795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32795 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,Z5455,Z1034,Z1034⟩,⟨Z1852,Z6378,Z1852,Z1852⟩,⟨Z2648,(R Z7368 u75 75),Z2648,Z2648⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4388,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5743,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2022 119),Z6712,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2989,(R Z7488 u77 77),Z2989,Z2989⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5007,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1456 96),Z5869,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z6959,Z2227,Z2227⟩,⟨(R u54 Z3167 54),Z7742,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5256,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1647 96),Z6162,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z7138,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1090 u81 81),Z5491,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6444,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7398 u77 77),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z293,Z4760,Z293,Z293⟩,⟨Z1250,Z5768,Z1250,Z1250⟩,⟨(R u112 Z2067 112),(R Z6780 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3017 51),Z7543,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u9 Z515 9),Z5100,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R Z1516 u77 77),Z5994,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2261 48),Z7016,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3255 119),Z7786,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5283,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1712,(R Z6260 u75 75),Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z7170,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3522⟩⟩,⟨⟨⟨Z173,Z3855,Z173,Z173⟩,⟨Z1126,Z5558,Z1126,Z1126⟩,⟨(R u54 Z1932 54),Z6560,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u119 Z2821 119),(R Z7420 u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z331,Z4817,Z331,Z331⟩,⟨(R u89 Z1340 89),Z5808,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6863,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3075,Z7595,Z3075,Z3075⟩⟩,⟨⟨Z622,Z5147,Z622,Z622⟩,⟨(R u96 Z1557 96),Z6056,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,(R Z7067 u75 75),Z2311,Z2311⟩,Z3333⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5353,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1760,(R Z6304 u77 77),Z1760,Z1760⟩,⟨(R u112 Z2478 112),(R Z7311 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩⟩,⟨⟨⟨Z192,Z3878,Z192,Z192⟩,⟨Z1175,Z5681,Z1175,Z1175⟩,⟨Z1977,Z6608,Z1977,Z1977⟩,⟨(R u119 Z2876 119),(R Z7455 u77 77),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z360,Z4906,Z360,Z360⟩,⟨(R Z1411 u75 75),Z5841,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2177 74),(R Z6932 u77 77),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7646,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z5198,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1603 96),(R Z6112 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2343 u77 77),Z7098,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3397⟩,⟨⟨Z1014,Z5404,Z1014,Z1014⟩,⟨Z1819,(R Z6340 u77 77),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z7333 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1039,Z5469,Z1039,Z1039⟩,⟨Z1859,Z6396,Z1859,Z1859⟩,⟨Z2669,(R Z7374 u75 75),Z2669,Z2669⟩⟩,⟨⟨Z277,Z4620,Z277,Z277⟩,⟨(R u32 Z1219 32),Z5747,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z6740,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2994 u121 121),Z7499,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u74 Z499 74),Z5028,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1481,(R Z5895 u77 77),Z1481,Z1481⟩,⟨(R Z2237 u75 75),Z6965,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3206 u118 118),Z7752,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z775 u75 75),Z5262,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1651 96),(R (R Z6234 u75 75) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z7144,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5497,Z1095,Z1095⟩,⟨Z1899,Z6460,Z1899,Z1899⟩,⟨(R u113 Z2726 113),(R Z7403 u77 77),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z297,Z4775,Z297,Z297⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5776,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),(R Z6786 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,Z7550,Z3032,Z3032⟩⟩,⟨⟨(R u9 Z524 9),Z5107,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1522 32),Z6008,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z7026,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7801,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z922,Z5298,Z922,Z922⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6268 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z7295 u75 75) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3564⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1138,Z5597,Z1138,Z1138⟩,⟨Z1954,Z6574,Z1954,Z1954⟩,⟨(R u119 Z2828 119),(R Z7425 u77 77),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z341,Z4848,Z341,Z341⟩,⟨(R u74 Z1347 74),Z5812,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2153,Z6887,Z2153,Z2153⟩,⟨Z3086,Z7603,Z3086,Z3086⟩⟩,⟨⟨(R u9 Z630 9),Z5163,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1561 96),Z6070,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,(R Z7073 u77 77),Z2315,Z2315⟩,Z3352⟩,⟨⟨Z979,Z5368,Z979,Z979⟩,⟨Z1765,(R Z6314 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z7317 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1185,Z5702,Z1185,Z1185⟩,⟨Z2004,Z6630,Z2004,Z2004⟩,⟨Z2959,(R Z7461 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z378,Z4926,Z378,Z378⟩,⟨(R u32 Z1425 32),Z5850,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R Z6937 u77 77),Z2189,Z2189⟩,⟨Z3141,Z7658,Z3141,Z3141⟩⟩,⟨⟨Z735,Z5215,Z735,Z735⟩,⟨(R u96 Z1607 96),Z6120,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2347 u77 77),Z7104,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3434⟩,⟨⟨Z1018,Z5411,Z1018,Z1018⟩,⟨Z1828,(R Z6344 u77 77),Z1828,Z1828⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7337 u75 75),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3760,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1044,Z5476,Z1044,Z1044⟩,⟨Z1865,Z6404,Z1865,Z1865⟩,⟨Z2673,(R Z7380 u75 75),Z2673,Z2673⟩⟩,⟨⟨Z285,Z4734,Z285,Z285⟩,⟨(R u96 Z1235 96),Z5751,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6747,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2998,Z7505,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z504 74),Z5062,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1490,Z5960,Z1490,Z1490⟩,⟨(R Z2241 u75 75),Z6976,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3223,Z7769,Z3223,Z3223⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5266,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),(R Z6241 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z7150,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R u54 Z1104 54),Z5503,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1919,Z6488,Z1919,Z1919⟩,⟨(R u54 Z2754 54),(R Z7409 u77 77),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z308,Z4797,Z308,Z308⟩,⟨Z1325,Z5782,Z1325,Z1325⟩,⟨(R u9 Z2087 9),Z6811,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R (R Z3047 u115 115) u121 121),Z7569,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z588 u10 10),Z5137,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1533 32),(R Z6038 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),(R Z7056 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7820,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z927,Z5306,Z927,Z927⟩,⟨Z1751,(R Z6284 u75 75),Z1751,Z1751⟩,⟨(R u48 Z2465 48),(R (R Z7300 u75 75) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3594⟩⟩,⟨⟨⟨Z184,Z3865,Z184,Z184⟩,⟨(R Z1145 u118 118),Z5649,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1963,Z6578,Z1963,Z1963⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7432 u77 77),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z348,Z4868,Z348,Z348⟩,⟨Z1380,Z5816,Z1380,Z1380⟩,⟨Z2164,(R Z6918 u75 75),Z2164,Z2164⟩,⟨Z3103,Z7611,Z3103,Z3103⟩⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨(R u32 Z1576 32),Z6080,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z7083,Z2326,Z2326⟩,Z3378⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5376,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1798,(R Z6320 u77 77),Z1798,Z1798⟩,⟨(R u112 Z2487 112),(R Z7322 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3641⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4172,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u119 Z1190 119),Z5712,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2013 119),Z6652,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7468 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z385,Z4937,Z385,Z385⟩,⟨(R u32 Z1432 32),Z5860,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,(R Z6944 u77 77),Z2205,Z2205⟩,⟨(R Z3152 u121 121),Z7671,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z739,Z5224,Z739,Z739⟩,⟨(R u32 Z1631 32),Z6136,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2360 48),Z7110,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3451⟩,⟨⟨Z1023,Z5420,Z1023,Z1023⟩,⟨Z1843,Z6352,Z1843,Z1843⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7353 u75 75),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5483,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1869,Z6424,Z1869,Z1869⟩,⟨(R Z2677 u115 115),(R Z7386 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z289,Z4753,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5759,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R Z6770 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,Z7532,Z3006,Z3006⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5071,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1503 89),Z5976,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2254 48),Z7002,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3248 119),Z7780,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5277,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6246 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2411 48),Z7156,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3515⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨(R u54 Z1114 54),Z5507,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1924,Z6544,Z1924,Z1924⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z7414 u77 77),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4805,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5788,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2110,Z6841,Z2110,Z2110⟩,⟨Z3052,Z7588,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z606 74),Z5143,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1547 96),Z6046,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,(R Z7061 u75 75),Z2295,Z2295⟩,Z3322⟩,⟨⟨(R Z933 u81 81),Z5312,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1756,(R Z6296 u77 77),Z1756,Z1756⟩,⟨(R u112 Z2474 112),(R (R Z7306 u75 75) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩⟩,⟨⟨⟨Z188,Z3870,Z188,Z188⟩,⟨Z1151,Z5669,Z1151,Z1151⟩,⟨(R Z1973 u118 118),Z6592,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2853 54),(R Z7447 u77 77),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z352,Z4875,Z352,Z352⟩,⟨Z1395,Z5834,Z1395,Z1395⟩,⟨(R u74 Z2169 74),(R Z6923 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3109,Z7621,Z3109,Z3109⟩⟩,⟨⟨(R Z693 u10 10),Z5186,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1599 96),Z6100,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z7092,Z2333,Z2333⟩,Z3392⟩,⟨⟨Z999,Z5389,Z999,Z999⟩,⟨(R Z1814 u115 115),(R Z6324 u77 77),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u113 Z2550 113),(R Z7326 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩⟩,⟨⟨⟨Z263,Z4224,Z263,Z263⟩,⟨Z1195,Z5724,Z1195,Z1195⟩,⟨(R u119 Z2017 119),Z6702,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2985,(R Z7476 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z403,Z4961,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5865,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z6950,Z2217,Z2217⟩,⟨Z3158,Z7685,Z3158,Z3158⟩⟩,⟨⟨Z743,Z5249,Z743,Z743⟩,⟨(R u96 Z1643 96),Z6144,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z7117,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3456⟩,⟨⟨Z1028,Z5440,Z1028,Z1028⟩,⟨Z1847,Z6364,Z1847,Z1847⟩,⟨(R u51 Z2636 51),(R Z7362 u75 75),(R u51 Z2636 51),(R u51 Z2636 51)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z5456,Z1036,Z1036⟩,⟨Z1854,Z6380,Z1854,Z1854⟩,⟨Z2666,(R Z7369 u75 75),Z2666,Z2666⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4512,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5744,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2023 119),Z6724,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2990,Z7491,Z2990,Z2990⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5019,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),Z5870,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z6961,Z2229,Z2229⟩,⟨(R u54 Z3176 54),Z7746,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5257,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1648 96),Z6164,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z7139,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1091 u81 81),Z5492,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6446,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7399 u77 77),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z294,Z4763,Z294,Z294⟩,⟨(R u89 Z1281 89),Z5770,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),(R Z6783 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z7544,Z3018,Z3018⟩⟩,⟨⟨Z518,Z5103,Z518,Z518⟩,⟨Z1519,Z5996,Z1519,Z1519⟩,⟨(R u112 Z2269 112),Z7019,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,Z7794,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5284,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6262 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7172,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3524⟩⟩,⟨⟨⟨Z174,Z3858,Z174,Z174⟩,⟨Z1127,Z5570,Z1127,Z1127⟩,⟨(R u54 Z1934 54),Z6564,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u119 Z2822 119),(R Z7421 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z332,Z4840,Z332,Z332⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5809,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2136,Z6866,Z2136,Z2136⟩,⟨Z3077,Z7598,Z3077,Z3077⟩⟩,⟨⟨(R u9 Z624 9),Z5152,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1558 96),Z6062,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,(R Z7068 u77 77),Z2312,Z2312⟩,Z3335⟩,⟨⟨Z967,Z5359,Z967,Z967⟩,⟨Z1761,(R Z6310 u77 77),Z1761,Z1761⟩,⟨(R u112 Z2479 112),(R Z7312 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩⟩,⟨⟨⟨Z193,Z3880,Z193,Z193⟩,⟨(R u119 Z1178 119),Z5684,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1990,Z6620,Z1990,Z1990⟩,⟨(R Z2892 u118 118),(R Z7458 u77 77),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z366,Z4910,Z366,Z366⟩,⟨(R u32 Z1419 32),Z5845,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2180 74),(R Z6933 u77 77),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7653,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z5211,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1604 96),Z6114,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2344 u77 77),Z7099,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3399⟩,⟨⟨Z1015,Z5405,Z1015,Z1015⟩,⟨Z1820,(R Z6341 u77 77),Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z7334 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,Z5470,Z1040,Z1040⟩,⟨Z1860,Z6398,Z1860,Z1860⟩,⟨Z2670,(R Z7375 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z281,Z4712,Z281,Z281⟩,⟨(R u32 Z1221 32),Z5748,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z6741,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2995 u121 121),Z7502,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u74 Z500 74),Z5053,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1482,Z5930,Z1482,Z1482⟩,⟨(R Z2238 u75 75),Z6969,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3208 u118 118),Z7756,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z777,Z5263,Z777,Z777⟩,⟨(R u96 Z1652 96),(R (R Z6236 u75 75) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z7145,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u54 Z1099 54),Z5498,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1901,Z6468,Z1901,Z1901⟩,⟨(R u54 Z2748 54),(R Z7404 u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z298,Z4779,Z298,Z298⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5779,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),(R Z6790 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,Z7551,Z3035,Z3035⟩⟩,⟨⟨Z531,Z5110,Z531,Z531⟩,⟨(R u32 Z1523 32),Z6020,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R (R Z7053 u75 75) u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7805,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z923,Z5303,Z923,Z923⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6270 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z7297 u75 75) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3566⟩⟩,⟨⟨⟨Z179,Z3862,Z179,Z179⟩,⟨Z1142,Z5603,Z1142,Z1142⟩,⟨Z1955,Z6575,Z1955,Z1955⟩,⟨(R u119 Z2833 119),(R Z7426 u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z342,Z4850,Z342,Z342⟩,⟨(R u74 Z1350 74),Z5813,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2158 u10 10),Z6889,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3087,Z7605,Z3087,Z3087⟩⟩,⟨⟨(R u9 Z631 9),Z5164,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1573 32),Z6074,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2317,(R Z7075 u77 77),Z2317,Z2317⟩,Z3359⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5371,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u51 Z1782 51),(R Z6315 u77 77),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2483 112),(R Z7318 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z5704,Z1186,Z1186⟩,⟨(R u119 Z2006 119),Z6632,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2962,(R Z7462 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z379,Z4928,Z379,Z379⟩,⟨(R u32 Z1426 32),Z5852,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z6938 u77 77),Z2200,Z2200⟩,⟨Z3146,Z7659,Z3146,Z3146⟩⟩,⟨⟨Z736,Z5217,Z736,Z736⟩,⟨(R u96 Z1608 96),Z6124,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z7105,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3436⟩,⟨⟨Z1019,Z5414,Z1019,Z1019⟩,⟨Z1831,(R Z6346 u77 77),Z1831,Z1831⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7340 u75 75),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5478,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1866,Z6412,Z1866,Z1866⟩,⟨Z2674,(R Z7381 u75 75),Z2674,Z2674⟩⟩,⟨⟨Z286,Z4736,Z286,Z286⟩,⟨(R u96 Z1236 96),Z5752,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6765 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z7510,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z505 74),Z5064,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1497 89),(R Z5966 u75 75),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2248 48),Z6980,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,Z7770,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5267,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6242 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),Z7151,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3509⟩⟩,⟨⟨⟨Z158,Z3842,Z158,Z158⟩,⟨(R u54 Z1105 54),Z5504,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1920,Z6492,Z1920,Z1920⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z7410 u77 77),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z309,Z4799,Z309,Z309⟩,⟨(R (R Z1330 u10 10) u25 25),Z5784,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u9 Z2090 9),Z6816,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3048 u121 121),Z7571,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z590,Z5139,Z590,Z590⟩,⟨(R u32 Z1534 32),(R Z6040 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R Z7058 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7821,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z5308,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1752,(R Z6288 u75 75),Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R (R Z7301 u75 75) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3595⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R Z1146 u118 118),Z5652,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1968,Z6579,Z1968,Z1968⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7444 u77 77),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z349,Z4870,Z349,Z349⟩,⟨(R Z1383 u25 25),Z5825,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u74 Z2166 74),(R Z6919 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3104,Z7612,Z3104,Z3104⟩⟩,⟨⟨Z679,Z5183,Z679,Z679⟩,⟨(R u32 Z1578 32),Z6092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z7086,Z2327,Z2327⟩,Z3380⟩,⟨⟨Z989,Z5377,Z989,Z989⟩,⟨Z1800,(R Z6321 u77 77),Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R Z7323 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3642⟩⟩,⟨⟨⟨Z247,Z4200,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5720,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2014,Z6664,Z2014,Z2014⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7471 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z4954,Z389,Z389⟩,⟨(R u96 Z1440 96),Z5862,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6945 u77 77),Z2209,Z2209⟩,⟨(R Z3153 u121 121),Z7675,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z740,Z5230,Z740,Z740⟩,⟨(R u32 Z1633 32),Z6138,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z7111,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨Z1024,Z5422,Z1024,Z1024⟩,⟨Z1844,Z6354,Z1844,Z1844⟩,⟨Z2628,(R Z7355 u75 75),Z2628,Z2628⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5484,Z1070,Z1070⟩,⟨Z1870,Z6426,Z1870,Z1870⟩,⟨(R Z2678 u115 115),(R Z7387 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z290,Z4754,Z290,Z290⟩,⟨(R u96 Z1244 96),Z5760,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R Z6771 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3008 51),Z7533,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5072,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u89 Z1505 89),Z5980,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),Z7003,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u119 Z3251 119),Z7781,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5278,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6248 u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2428 112),Z7157,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3849,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u54 Z1115 54),Z5508,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u54 Z1927 54),Z6546,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u119 Z2815 119),(R Z7415 u77 77),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4807,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5801,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2130 u121 121),Z6849,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3054,Z7589,Z3054,Z3054⟩⟩,⟨⟨(R Z616 u75 75),Z5144,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1548 96),Z6048,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2300,(R Z7062 u75 75),Z2300,Z2300⟩,Z3326⟩,⟨⟨(R Z934 u81 81),Z5313,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1757,(R Z6298 u77 77),Z1757,Z1757⟩,⟨(R u112 Z2475 112),(R Z7307 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩⟩,⟨⟨⟨Z189,Z3871,Z189,Z189⟩,⟨Z1160,Z5671,Z1160,Z1160⟩,⟨(R Z1974 u118 118),Z6596,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2865 u55 55),(R Z7451 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5835,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2170,(R Z6925 u75 75),Z2170,Z2170⟩,⟨Z3115,Z7643,Z3115,Z3115⟩⟩,⟨⟨(R Z694 u10 10),Z5189,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1600 96),(R Z6106 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,Z7093,Z2335,Z2335⟩,Z3393⟩,⟨⟨Z1001,Z5393,Z1001,Z1001⟩,⟨(R Z1815 u115 115),(R Z6326 u77 77),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u113 Z2551 113),(R Z7329 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩⟩,⟨⟨⟨Z267,Z4236,Z267,Z267⟩,⟨(R u32 Z1206 32),Z5727,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2019 119),Z6704,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2986,(R Z7477 u77 77),Z2986,Z2986⟩⟩,⟨⟨Z404,Z4993,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5866,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z6951,Z2218,Z2218⟩,⟨(R u54 Z3163 54),Z7734,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z746,Z5252,Z746,Z746⟩,⟨(R u96 Z1644 96),Z6148,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z7129,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3458⟩,⟨⟨Z1029,Z5441,Z1029,Z1029⟩,⟨Z1848,Z6366,Z1848,Z1848⟩,⟨Z2645,(R Z7363 u75 75),Z2645,Z2645⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1037,Z5459,Z1037,Z1037⟩,⟨Z1856,Z6390,Z1856,Z1856⟩,⟨Z2667,(R Z7370 u75 75),Z2667,Z2667⟩⟩,⟨⟨Z275,Z4536,Z275,Z275⟩,⟨(R u32 Z1216 32),Z5745,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R Z6732 u75 75),Z2025,Z2025⟩,⟨Z2992,Z7492,Z2992,Z2992⟩⟩,⟨⟨(R u74 Z497 74),Z5024,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1466,Z5871,Z1466,Z1466⟩,⟨Z2232,Z6962,Z2232,Z2232⟩,⟨Z3181,Z7748,Z3181,Z3181⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5259,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1649 96),Z6166,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z7142,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1093 u81 81),Z5494,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6448,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),(R Z7401 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z295,Z4769,Z295,Z295⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5772,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),(R Z6784 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3022 u57 57),Z7545,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z519,Z5104,Z519,Z519⟩,⟨(R u32 Z1520 32),Z6004,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z7021,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,Z7796,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5287,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6264 u75 75),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2433 112),(R (R Z7293 u75 75) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3525⟩⟩,⟨⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1129,Z5583,Z1129,Z1129⟩,⟨(R u54 Z1943 54),Z6568,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u119 Z2823 119),(R Z7422 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z333,Z4843,Z333,Z333⟩,⟨(R u89 Z1342 89),Z5810,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2144,Z6867,Z2144,Z2144⟩,⟨Z3078,Z7599,Z3078,Z3078⟩⟩,⟨⟨(R u9 Z625 9),Z5157,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1559 96),Z6064,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,(R Z7069 u77 77),Z2313,Z2313⟩,Z3337⟩,⟨⟨Z968,Z5360,Z968,Z968⟩,⟨Z1762,(R Z6312 u77 77),Z1762,Z1762⟩,⟨(R u112 Z2480 112),(R Z7313 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1181 119),Z5692,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2001 u55 55),Z6628,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2946,(R Z7459 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z372,Z4912,Z372,Z372⟩,⟨(R u32 Z1420 32),Z5848,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2182 74),(R Z6934 u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3133,Z7654,Z3133,Z3133⟩⟩,⟨⟨(R u74 Z716 74),Z5212,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1605 96),Z6116,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2345 u77 77),Z7100,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3432⟩,⟨⟨Z1016,Z5409,Z1016,Z1016⟩,⟨Z1821,(R Z6342 u77 77),Z1821,Z1821⟩,⟨(R Z2574 u118 118),(R Z7335 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3758,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1041,Z5473,Z1041,Z1041⟩,⟨Z1863,Z6400,Z1863,Z1863⟩,⟨Z2671,(R Z7376 u75 75),Z2671,Z2671⟩⟩,⟨⟨Z282,Z4720,Z282,Z282⟩,⟨(R u96 Z1229 96),Z5749,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z6745,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u121 121),Z7503,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u74 Z501 74),Z5056,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1486,Z5950,Z1486,Z1486⟩,⟨(R Z2239 u75 75),Z6973,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3210 u118 118),Z7757,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5264,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),(R Z6238 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z7146,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,Z5501,Z1101,Z1101⟩,⟨Z1912,Z6472,Z1912,Z1912⟩,⟨(R u54 Z2749 54),(R Z7405 u77 77),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z299,Z4782,Z299,Z299⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5780,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2079,(R Z6791 u77 77),Z2079,Z2079⟩,⟨Z3044,Z7555,Z3044,Z3044⟩⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u32 Z1531 32),Z6024,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z7054 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7806,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z924,Z5304,Z924,Z924⟩,⟨Z1749,(R Z6272 u75 75),Z1749,Z1749⟩,⟨(R u112 Z2437 112),(R (R Z7298 u75 75) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3572⟩⟩,⟨⟨⟨Z180,Z3863,Z180,Z180⟩,⟨(R Z1143 u118 118),Z5624,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1957,Z6576,Z1957,Z1957⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7427 u77 77),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z345,Z4854,Z345,Z345⟩,⟨(R u74 Z1353 74),Z5814,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),Z6894,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3092,Z7606,Z3092,Z3092⟩⟩,⟨⟨Z634,Z5167,Z634,Z634⟩,⟨(R u32 Z1574 32),Z6076,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,(R Z7080 u77 77),Z2318,Z2318⟩,Z3372⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5372,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6316 u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2484 112),(R Z7319 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1187 119),Z5706,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2009 119),Z6644,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2965,(R Z7465 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z380,Z4932,Z380,Z380⟩,⟨(R u32 Z1430 32),Z5857,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,(R Z6939 u77 77),Z2203,Z2203⟩,⟨Z3147,Z7661,Z3147,Z3147⟩⟩,⟨⟨Z737,Z5219,Z737,Z737⟩,⟨(R u32 Z1627 32),Z6132,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z7106,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3437⟩,⟨⟨Z1021,Z5416,Z1021,Z1021⟩,⟨Z1834,(R Z6348 u77 77),Z1834,Z1834⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7341 u75 75),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5479,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1867,Z6414,Z1867,Z1867⟩,⟨(R Z2675 u115 115),(R Z7382 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z287,Z4742,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5753,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6767 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3004 51),Z7524,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5065,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1499 89),(R Z5968 u75 75),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2249 48),Z6994,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3235 u55 55),Z7776,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5274,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6243 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z7152,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩⟩,⟨⟨⟨Z159,Z3845,Z159,Z159⟩,⟨(R u54 Z1108 54),Z5505,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1922,Z6534,Z1922,Z1922⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7411 u77 77),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z310,Z4802,Z310,Z310⟩,⟨(R Z1333 u10 10),Z5785,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u9 Z2096 9),Z6822,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7572,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z5140,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1535 32),(R Z6042 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z7059 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7822,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z5309,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1754,(R Z6292 u75 75),Z1754,Z1754⟩,⟨(R u112 Z2472 112),(R (R Z7304 u75 75) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3596⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R Z1147 u118 118),Z5658,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1971 u118 118),Z6580,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7445 u77 77),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z350,Z4871,Z350,Z350⟩,⟨(R u89 Z1388 89),Z5827,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,(R Z6920 u75 75),Z2167,Z2167⟩,⟨Z3105,Z7616,Z3105,Z3105⟩⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨(R u32 Z1580 32),Z6096,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2329,Z7087,Z2329,Z2329⟩,Z3384⟩,⟨⟨Z992,Z5381,Z992,Z992⟩,⟨Z1809,(R Z6322 u77 77),Z1809,Z1809⟩,⟨(R u113 Z2509 113),(R Z7324 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩⟩,⟨⟨⟨Z261,Z4212,Z261,Z261⟩,⟨(R u119 Z1193 119),Z5721,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2015 119),Z6668,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7472 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z395,Z4955,Z395,Z395⟩,⟨(R u96 Z1444 96),Z5863,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,⟨(R Z3156 u121 121),Z7676,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z741,Z5233,Z741,Z741⟩,⟨(R u32 Z1636 32),Z6140,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z7115,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3454⟩,⟨⟨Z1025,Z5426,Z1025,Z1025⟩,⟨Z1845,Z6356,Z1845,Z1845⟩,⟨(R u51 Z2633 51),(R Z7356 u75 75),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3813,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1077,Z5486,Z1077,Z1077⟩,⟨Z1871,Z6428,Z1871,Z1871⟩,⟨(R Z2679 u115 115),(R Z7395 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z291,Z4757,Z291,Z291⟩,⟨(R u96 Z1245 96),Z5764,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),(R Z6772 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,Z7539,Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5078,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R u48 Z2259 48),Z7007,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3252 119),Z7784,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z883,Z5280,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6254 u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2429 112),Z7160,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3852,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1122,Z5537,Z1122,Z1122⟩,⟨(R u54 Z1930 54),Z6548,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u119 Z2816 119),(R Z7416 u77 77),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4808,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),Z5803,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6855,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3056,Z7590,Z3056,Z3056⟩⟩,⟨⟨(R u9 Z619 9),Z5145,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1549 96),Z6052,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,(R Z7065 u75 75),Z2305,Z2305⟩,Z3328⟩,⟨⟨Z936,Z5316,Z936,Z936⟩,⟨Z1758,(R Z6300 u77 77),Z1758,Z1758⟩,⟨(R u112 Z2476 112),(R Z7308 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩⟩,⟨⟨⟨Z190,Z3874,Z190,Z190⟩,⟨Z1162,Z5678,Z1162,Z1162⟩,⟨(R Z1975 u118 118),Z6598,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 Z2872 119),(R Z7453 u77 77),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z354,Z4903,Z354,Z354⟩,⟨(R u89 Z1399 89),Z5836,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2171 74),(R Z6926 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3121,Z7644,Z3121,Z3121⟩⟩,⟨⟨Z695,Z5192,Z695,Z695⟩,⟨(R u96 Z1601 96),(R Z6108 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z7094,Z2338,Z2338⟩,Z3394⟩,⟨⟨Z1005,Z5394,Z1005,Z1005⟩,⟨(R Z1817 u115 115),(R Z6328 u77 77),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u113 Z2552 113),(R Z7330 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4240,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5733,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2020 119),Z6708,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2987,(R Z7486 u77 77),Z2987,Z2987⟩⟩,⟨⟨Z405,Z5001,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5867,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z6952,Z2223,Z2223⟩,⟨Z3165,Z7735,Z3165,Z3165⟩⟩,⟨⟨Z747,Z5253,Z747,Z747⟩,⟨(R u96 Z1645 96),Z6158,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z7130,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3460⟩,⟨⟨Z1030,Z5453,Z1030,Z1030⟩,⟨Z1850,Z6368,Z1850,Z1850⟩,⟨Z2646,(R Z7364 u75 75),Z2646,Z2646⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z5468,Z1038,Z1038⟩,⟨Z1857,Z6392,Z1857,Z1857⟩,⟨Z2668,(R Z7371 u75 75),Z2668,Z2668⟩⟩,⟨⟨Z276,Z4604,Z276,Z276⟩,⟨(R u32 Z1218 32),Z5746,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z6736,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u121 121),Z7495,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z498 74),Z5027,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1476,Z5872,Z1476,Z1476⟩,⟨Z2236,Z6964,Z2236,Z2236⟩,⟨(R Z3205 u118 118),Z7751,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z774 u77 77),Z5260,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1650 96),Z6168,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z7143,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1094 u81 81),Z5495,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6456,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R Z7402 u77 77),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z296,Z4773,Z296,Z296⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5775,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6785 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,Z7546,Z3031,Z3031⟩⟩,⟨⟨Z522,Z5106,Z522,Z522⟩,⟨(R u32 Z1521 32),Z6006,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z7024,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7797,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z5290,Z920,Z920⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6266 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z7294 u75 75) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3536⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨Z1133,Z5586,Z1133,Z1133⟩,⟨Z1951,Z6573,Z1951,Z1951⟩,⟨(R u119 Z2827 119),(R Z7424 u77 77),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z336,Z4846,Z336,Z336⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5811,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2150,Z6868,Z2150,Z2150⟩,⟨Z3080,Z7602,Z3080,Z3080⟩⟩,⟨⟨Z628,Z5160,Z628,Z628⟩,⟨(R u96 Z1560 96),Z6068,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,(R Z7072 u77 77),Z2314,Z2314⟩,Z3339⟩,⟨⟨Z970,Z5362,Z970,Z970⟩,⟨Z1763,(R Z6313 u77 77),Z1763,Z1763⟩,⟨(R u112 Z2481 112),(R Z7314 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u119 Z1184 119),Z5697,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2002 u55 55),Z6629,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2958,(R Z7460 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z377,Z4916,Z377,Z377⟩,⟨(R u32 Z1424 32),Z5849,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,(R Z6936 u77 77),Z2183,Z2183⟩,⟨Z3139,Z7657,Z3139,Z3139⟩⟩,⟨⟨(R Z721 u77 77),Z5213,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1606 96),Z6118,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2346 u77 77),Z7101,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3433⟩,⟨⟨Z1017,Z5410,Z1017,Z1017⟩,⟨Z1822,(R Z6343 u77 77),Z1822,Z1822⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7336 u75 75),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5475,Z1042,Z1042⟩,⟨Z1864,Z6402,Z1864,Z1864⟩,⟨Z2672,(R Z7377 u75 75),Z2672,Z2672⟩⟩,⟨⟨Z283,Z4732,Z283,Z283⟩,⟨(R u96 Z1232 96),Z5750,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6746,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2997 u121 121),Z7504,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 Z503 74),Z5058,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1489 u25 25),Z5951,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2240 u75 75),Z6975,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3211,Z7758,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5265,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),(R Z6240 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z7149,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3831,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u54 Z1102 54),Z5502,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1918,Z6484,Z1918,Z1918⟩,⟨(R u54 Z2750 54),(R Z7408 u77 77),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z300,Z4784,Z300,Z300⟩,⟨Z1307,Z5781,Z1307,Z1307⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,⟨(R (R Z3046 u115 115) u121 121),Z7568,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z574,Z5133,Z574,Z574⟩,⟨(R u32 Z1532 32),Z6032,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R Z7055 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7807,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z925,Z5305,Z925,Z925⟩,⟨Z1750,(R Z6282 u75 75),Z1750,Z1750⟩,⟨(R u48 Z2462 48),(R (R Z7299 u75 75) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3589⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,⟨(R Z1144 u118 118),Z5645,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1959,Z6577,Z1959,Z1959⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7428 u77 77),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z347,Z4865,Z347,Z347⟩,⟨Z1360,Z5815,Z1360,Z1360⟩,⟨(R Z2162 u10 10),(R (R Z6917 u75 75) u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3101,Z7610,Z3101,Z3101⟩⟩,⟨⟨(R u9 Z637 9),Z5170,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1575 32),Z6078,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,Z7082,Z2319,Z2319⟩,Z3375⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5374,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1796,(R Z6318 u77 77),Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R Z7320 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1189 119),Z5707,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2010,Z6648,Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7466 u77 77),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z383,Z4935,Z383,Z383⟩,⟨(R u32 Z1431 32),Z5859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,(R Z6940 u77 77),Z2204,Z2204⟩,⟨Z3151,Z7667,Z3151,Z3151⟩⟩,⟨⟨Z738,Z5220,Z738,Z738⟩,⟨(R u32 Z1628 32),Z6134,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z7109,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3439⟩,⟨⟨Z1022,Z5417,Z1022,Z1022⟩,⟨Z1839,Z6350,Z1839,Z1839⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7342 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5480,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1868,Z6416,Z1868,Z1868⟩,⟨(R Z2676 u115 115),(R Z7385 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z288,Z4751,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5757,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R Z6769 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,Z7525,Z3005,Z3005⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5068,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1501,(R Z5970 u77 77),Z1501,Z1501⟩,⟨(R u48 Z2253 48),Z6995,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),Z7779,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5275,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6244 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z7155,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3512⟩⟩,⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨(R u54 Z1113 54),Z5506,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1923,Z6536,Z1923,Z1923⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z7413 u77 77),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z320,Z4804,Z320,Z320⟩,⟨(R u89 Z1335 89),Z5787,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6840,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7576,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z605 74),Z5142,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1546 96),(R Z6044 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2292,(R Z7060 u75 75),Z2292,Z2292⟩,Z3318⟩,⟨⟨(R Z932 u81 81),Z5310,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1755,(R Z6294 u77 77),Z1755,Z1755⟩,⟨(R u112 Z2473 112),(R (R Z7305 u75 75) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩⟩,⟨⟨⟨Z187,Z3869,Z187,Z187⟩,⟨Z1148,Z5668,Z1148,Z1148⟩,⟨Z1972,Z6590,Z1972,Z1972⟩,⟨Z2840,(R Z7446 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z351,Z4874,Z351,Z351⟩,⟨(R u89 Z1390 89),Z5832,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2168,(R Z6922 u75 75),Z2168,Z2168⟩,⟨Z3108,Z7617,Z3108,Z3108⟩⟩,⟨⟨(R Z692 u10 10),Z5185,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1582 32),Z6098,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z7088,Z2332,Z2332⟩,Z3388⟩,⟨⟨Z993,Z5388,Z993,Z993⟩,⟨(R Z1812 u115 115),(R Z6323 u77 77),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7325 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,Z3651⟩⟩,⟨⟨⟨Z262,Z4220,Z262,Z262⟩,⟨(R u119 Z1194 119),Z5723,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2016,Z6672,Z2016,Z2016⟩,⟨Z2984,(R Z7473 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z401,Z4957,Z401,Z401⟩,⟨(R u96 Z1445 96),Z5864,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2214,Z6947,Z2214,Z2214⟩,⟨(R Z3157 u121 121),Z7677,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z742,Z5247,Z742,Z742⟩,⟨(R u32 Z1642 32),Z6142,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z7116,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3455⟩,⟨⟨Z1027,Z5436,Z1027,Z1027⟩,⟨Z1846,Z6362,Z1846,Z1846⟩,⟨(R u51 Z2634 51),(R Z7360 u75 75),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3814,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1082,Z5488,Z1082,Z1082⟩,⟨Z1873,Z6440,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7397 u75 75),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z292,Z4759,Z292,Z292⟩,⟨(R u96 Z1247 96),Z5765,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),(R Z6779 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3016 51),Z7540,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u9 Z513 9),Z5093,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1510 89),Z5992,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2260 48),Z7010,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3254 119),Z7785,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z894,Z5282,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6258 u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2430 112),Z7161,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3521⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,⟨Z1124,Z5557,Z1124,Z1124⟩,⟨Z1931,Z6558,Z1931,Z1931⟩,⟨(R u119 Z2817 119),(R Z7417 u77 77),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4811,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5807,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6856,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3067,Z7591,Z3067,Z3067⟩⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨(R u96 Z1556 96),Z6054,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2310,(R Z7066 u75 75),Z2310,Z2310⟩,Z3331⟩,⟨⟨(R u51 Z943 51),Z5322,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1759,(R Z6302 u77 77),Z1759,Z1759⟩,⟨(R u112 Z2477 112),(R Z7310 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩⟩,⟨⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R Z1173 u55 55),Z5679,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1976 u118 118),Z6600,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2873 119),(R Z7454 u77 77),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z357,Z4904,Z357,Z357⟩,⟨(R u89 Z1401 89),Z5837,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2172 74),(R Z6930 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7645,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z5193,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1602 96),(R Z6110 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z7095,Z2342,Z2342⟩,Z3395⟩,⟨⟨Z1010,Z5401,Z1010,Z1010⟩,⟨Z1818,(R Z6338 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z7331 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4248,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5738,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,Z6710,Z2021,Z2021⟩,⟨Z2988,(R Z7487 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5003,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1452 96),Z5868,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z6957,Z2226,Z2226⟩,⟨(R u54 Z3166 54),Z7739,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z748,Z5255,Z748,Z748⟩,⟨(R u96 Z1646 96),Z6160,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z7137,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3462⟩,⟨⟨Z1031,Z5454,Z1031,Z1031⟩,⟨Z1851,Z6376,Z1851,Z1851⟩,⟨Z2647,(R Z7367 u75 75),Z2647,Z2647⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32795 ok32795)
