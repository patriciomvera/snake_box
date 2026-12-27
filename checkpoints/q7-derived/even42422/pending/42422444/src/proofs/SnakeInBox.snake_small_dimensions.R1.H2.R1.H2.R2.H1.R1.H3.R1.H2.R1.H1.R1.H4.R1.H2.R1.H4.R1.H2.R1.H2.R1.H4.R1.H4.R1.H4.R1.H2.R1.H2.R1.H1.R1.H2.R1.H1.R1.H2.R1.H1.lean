import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s40104 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 1523884) (lf 7896125284738862252062) (lf 1523884) (lf 1523884)) (node (lf 59928551661581) (lf 738678859909857306) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443613413) (lf 9002902902068126203924) (lf 16443613413) (lf 16443613413))) (node (node (lf 113811198828687) (lf 3293523) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996881045) (lf 7600869301964008489006) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 1157559258209747018) (lf 16174948553) (lf 16174948553)) (node (lf 13429734148749316948012) (lf 1108019656671526934) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 9372026955618059157562) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068499) (lf 9002920909869565952008) (lf 135804653068499) (lf 135804653068499)) (node (lf 1117027413064843444) (lf 111061815083046) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 160532187676709) (lf 7896134284241535614992) (lf 160532187676709) (lf 160532187676709)) (node (lf 1468229558850879559) (lf 9372081032898448162936) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 6241820749) (lf 90169483231246) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 9076897070334237114436) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 84122371432583) (lf 3260711) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 9150368779262130241576) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 1157559255659610148) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798631) (lf 9224480003735157653524) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316511015049) (lf 3539297) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505322663) (lf 7896134300734210031662) (lf 135802505322663) (lf 135802505322663)) (node (lf 117661972979906) (lf 1157562559697469558) (lf 117661972979906) (lf 117661972979906)) (node (lf 7584145455) (lf 9076545766473557393434) (lf 7584145455) (lf 7584145455))) (node (node (lf 119857371906203) (lf 981891933230809140) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325175) (lf 9298276015816687157320) (lf 17114325175) (lf 17114325175)) (node (lf 5973385241) (lf 909804095509020684) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672183) (lf 8560235097389424853030) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100617059377319) (lf 7895963151853741735960) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1157559253780561928) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 8707754993589701623822) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889951) (lf 8560235117180634153034) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226767) (lf 9371846801737359360040) (lf 12819226767) (lf 12819226767)) (node (lf 6375989319) (lf 13288611910) (lf 6375989319) (lf 6375989319)) (node (lf 13282196222757367775272) (lf 1107976775717404694) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5704491029) (lf 3211631) (lf 5704491029) (lf 5704491029)) (node (lf 12416639145) (lf 9372062977818008420398) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 9126985736) (lf 121510330785989) (lf 121510330785989)) (node (lf 111225898279994892218925104) (lf 9224263834251578359834) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 8117288054694580748428) (lf 963886881576763476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548465) (lf 9372062994310682837068) (lf 1548465) (lf 1548465)) (node (lf 67626206978123) (lf 137448349712396) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 111063962566726) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 22542605918217) (lf 6862900449926877265948) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 1157516373229092878) (lf 128106595147913) (lf 128106595147913)) (node (lf 778321) (lf 1044916484389912596) (lf 778321) (lf 778321)) (lf 3187075))) (node (node (node (lf 25840603766799) (lf 3293511) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 9298239969427482083368) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 1157554859760517188) (lf 5436465225) (lf 5436465225)) (node (lf 8255283307) (lf 945864778902454294) (lf 8255283307) (lf 8255283307))) (node (node (lf 3691192343) (lf 3375481) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610971) (lf 7896134305132256542774) (lf 138001528610971) (lf 138001528610971)) (node (lf 9002984002601856041108) (lf 108860778528776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 8560036937906308562980) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999903581619609754) (lf 9371657637358869921808) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178125984563269) (lf 9371927890719907987540) (lf 178125984563269) (lf 178125984563269)) (node (lf 138003676356811) (lf 747675606019391502) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243696219) (lf 135254024044626) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 128104984289445) (lf 6715371534432717832222) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328519692063703115) (lf 1157552657516003348) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2105561) (lf 108861583835156) (lf 2105561) (lf 2105561)) (lf 3195149)))) (node (node (node (node (lf 13355786375) (lf 3490077) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 8855364983772758523934) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 1157536165243994138) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547813) (lf 8560199058696801173524) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354318991) (lf 3359063) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925844) (lf 7896026214343152943150) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1728595) (lf 1157554860700041298) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 7231862351899992031258) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972878685320454280) (lf 918841537642201128) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341815) (lf 8855365006862502707272) (lf 4228341815) (lf 4228341815)) (node (lf 999917878962176198) (lf 9076743914961557405704) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827109511283) (lf 134151559610406) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229502117) (lf 9371900831738748370960) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486189767) (lf 1157502079175065608) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832853205) (lf 107761669537806) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245789) (lf 8560199086184591867974) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 110511187370119) (lf 3424553) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 7527091329569755938856) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1157532867514368038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257831) (lf 882790193923571734) (lf 15638257831) (lf 15638257831))) (node (node (lf 6493974569610265067656) (lf 3260771) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135252279746726) (lf 9371873826633658515502) (lf 135252279746726) (lf 135252279746726)) (node (lf 64327135158341) (lf 5682236760618164142088) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523702319) (lf 115459056353306) (lf 8523702319) (lf 8523702319))) (node (node (lf 1286173) (lf 963877534855512118) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 8855365009061525962828) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14564384981) (lf 7305604284502109274124) (lf 14564384981) (lf 14564384981)) (node (lf 135805189939383) (lf 9224317884044176670758) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127004935774343) (lf 7600869289869380583448) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 9395511308) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604047) (lf 8707773007988211138574) (lf 8523604047) (lf 8523604047)) (node (lf 1153061709118619870) (lf 9224434997425697816650) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1207006484530069517) (lf 3522881) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703087) (lf 9371864816135868874792) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 14093533217) (lf 114912858267791) (lf 114912858267791)) (node (lf 128108474212521) (lf 13556596758) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 3342703) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 8855355988668131672116) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 1125974681820774408) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011597586608) (lf 9224317877447106904090) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 17044242358287) (lf 1135024766928781398) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 8855401038958056620110) (lf 2105529) (lf 2105529)) (node (lf 67626072629275) (lf 8560181039900245147660) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456441) (lf 134153707094086) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 89464347826477860678582280) (lf 7527028272577902870556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 1157532865903755278) (lf 119310502109321) (lf 119310502109321)) (node (lf 663585) (lf 6051225691885624573972) (lf 663585) (lf 663585)) (lf 3350935))) (node (node (node (lf 1216014782356914191) (lf 3424585) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686353) (lf 9372080988917983051816) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1157536168196784198) (lf 7583965261) (lf 7583965261)) (node (lf 8255266891) (lf 945866977925742614) (lf 8255266891) (lf 8255266891))) (node (node (lf 47832447000599) (lf 3473785) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 9371900852629469298742) (lf 8389107771) (lf 8389107771)) (node (lf 52232641470487) (lf 129751499767816) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528305913909) (lf 115459727441956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270365) (lf 9371720687753653223440) (lf 270365) (lf 270365)) (node (lf 125907840344261) (lf 9372062998708729348180) (lf 125907840344261) (lf 125907840344261)) (node (lf 120410684874907) (lf 945833992576483342) (lf 120410684874907) (lf 120410684874907)) (node (lf 114248139087094465260372026) (lf 135255500439656) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 128104984289417) (lf 7527046288075924013086) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486246157188972619) (lf 90170758299670) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 876647) (lf 129752305074196) (lf 876647) (lf 876647)) (lf 3211535)))) (node (node (node (node (lf 891803995215036551) (lf 3195173) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879686309) (lf 9298239963929923944478) (lf 11879686309) (lf 11879686309)) (node (lf 130306960629963) (lf 1157560354500165658) (lf 130306960629963) (lf 130306960629963)) (node (lf 860263) (lf 9224281845351552991252) (lf 860263) (lf 860263))) (node (node (lf 44531361882121) (lf 3539291) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 8855337970971087274030) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1157554862176436328) (lf 6107603027) (lf 6107603027)) (node (lf 1135039063399366828) (lf 8707601877799440515098) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6107144219) (lf 1144021519011135528) (lf 6107144219) (lf 6107144219)) (node (lf 4228243487) (lf 8855392028460266979400) (lf 4228243487) (lf 4228243487)) (node (lf 1108007568553951430) (lf 7305550241306580729868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440148023) (lf 8560172046994641551398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125356406538405) (lf 9372062961325334003728) (lf 125356406538405) (lf 125356406538405)) (node (lf 127008023109831) (lf 1157516372826439688) (lf 127008023109831) (lf 127008023109831)) (node (lf 14832804045) (lf 127552879132686) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513899808129212) (lf 9224281872839343685702) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 110512261177481) (lf 3391789) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 9371765736944066543656) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1157552658723962918) (lf 1695823) (lf 1695823)) (node (lf 1108013067185733798) (lf 1125984577425457174) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7674638256168252833928) (lf 3211625) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 9371900848231422787630) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 8559928836122088685576) (lf 64327672045637) (lf 64327672045637)) (node (lf 13503584177088205996110) (lf 135250265948186) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 85837127663781805736230924) (lf 963880284506996808) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 9371900864724097204300) (lf 466993) (lf 466993)) (node (lf 14564368585) (lf 107761535320076) (lf 14564368585) (lf 14564368585)) (node (lf 1117028512710705334) (lf 108864805060676) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 819750800968704134) (lf 9371864807339775852568) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485861384) (lf 1157533965281181708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587355) (lf 8560235084195285319694) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 9076843034835289964626) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112711552868493) (lf 3227973) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 9298086847040151207976) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 17248878696) (lf 122609439662223) (lf 122609439662223)) (node (lf 136904835670185) (lf 16375513110) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 9371873829932193398836) (lf 16711622809) (lf 16711622809)) (node (lf 134704738771093) (lf 9076491713382424199176) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255348851) (lf 9076861018447473901594) (lf 8255348851) (lf 8255348851))) (node (node (lf 52231030431767) (lf 1144052856904466556) (lf 52231030431767) (lf 52231030431767)) (node (lf 1614019) (lf 8855419053356566134862) (lf 1614019) (lf 1614019)) (node (lf 138003542139091) (lf 9224317869750525509644) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302006923448) (lf 127556905664586) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 92919941079177) (lf 9371765730346996776988) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1157554856136638478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827025) (lf 9002704743684521541652) (lf 1827025) (lf 1827025)) (lf 3514795))) (node (node (node (lf 96216999387271) (lf 3162443) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 7600959372857044434988) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965201) (lf 1098987168514752545) (lf 7583965201) (lf 7583965201)) (node (lf 68726792478765) (lf 1126010965704917014) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 9150666024534118629430) (lf 8389107757) (lf 8389107757)) (node (lf 65427317907479) (lf 7305793433487435923464) (lf 65427317907479) (lf 65427317907479)) (node (lf 13724918087124272185396) (lf 135250937036836) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1319069) (lf 9371756716550672252944) (lf 1319069) (lf 1319069)) (node (lf 1026932878649893058) (lf 9372062999808240975958) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8191345281055680184474) (lf 84671925010446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139654890217658) (lf 137454792163436) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 8560081976655523119240) (lf 8855220868584682405918) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119860459299010) (lf 141300532297750) (lf 119860459299010) (lf 119860459299010)) (node (lf 1892581) (lf 7305793440084505690132) (lf 1892581) (lf 1892581)) (lf 3408145)))) (node (node (node (node (lf 40134926016521) (lf 3326245) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 7379481348182792060968) (lf 11611185293) (lf 11611185293)) (node (lf 114912724033677) (lf 1157532867380150308) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 9003074038853966594068) (lf 974951) (lf 974951))) (node (node (lf 82209907429036952849055752) (lf 3440993) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65425170161687) (lf 8855355985369596788782) (lf 65425170161687) (lf 65425170161687)) (node (lf 7718264915) (lf 1157559260491448428) (lf 7718264915) (lf 7718264915)) (node (lf 8523751531) (lf 7453232287984164061210) (lf 8523751531) (lf 8523751531))) (node (node (lf 120407194837147) (lf 981891932693938220) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325087) (lf 9371909869724328706120) (lf 12819325087) (lf 12819325087)) (node (lf 8120901719) (lf 9224038646573628030988) (lf 8120901719) (lf 8120901719)) (node (lf 113039213253971786519593046) (lf 8560181054193896308774) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1324087980348211239) (lf 6198817661073102192664) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489772093634) (lf 1157536164036034568) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14832738461) (lf 137448483930126) (lf 14832738461) (lf 14832738461)) (node (lf 69827243728991) (lf 9224317901636362715206) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 900812294115631238) (lf 3424565) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702695) (lf 9150422822457658785832) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 1157562554328760358) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642281) (lf 891803990382395414) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 221207) (lf 3342697) (lf 221207) (lf 221207)) (node (lf 8120639541) (lf 9150666020136072118318) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400518164) (lf 8559955857719852957704) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 7748524308352129875994) (lf 1974385) (lf 1974385))) (node (node (lf 103914386186381) (lf 1080976073842098252) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564849) (lf 9150666036628746534988) (lf 1564849) (lf 1564849)) (node (lf 14564270233) (lf 127552744914956) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950943288) (lf 129755526299716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1035927981531652230) (lf 9372026936926361485336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1157554856002420748) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967038111) (lf 9932292116) (lf 14967038111) (lf 14967038111)) (node (lf 2105599) (lf 9076897078030818508882) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112161729937549) (lf 3162439) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702697) (lf 9150548923247225389096) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728590) (lf 17249026170) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9150634525732254580904) (lf 909834881834975254) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 116560313385109) (lf 3162487) (lf 116560313385109) (lf 116560313385109)) (node (lf 16845873339) (lf 8855337975369133785142) (lf 16845873339) (lf 16845873339)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332435) (lf 9224480007033692536858) (lf 8255332435) (lf 8255332435))) (node (node (lf 105014032031887) (lf 7379409277394614468624) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 9298276019115222040654) (lf 1613893) (lf 1613893)) (node (lf 138003542139035) (lf 7305577264003856629774) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827377979483) (lf 137452510462026) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101716168335497) (lf 9371864809538799108124) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 10805739540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1810641) (lf 7231871355800711905300) (lf 1810641) (lf 1810641)) (lf 3211529))) (node (node (node (lf 113811198713999) (lf 3293515) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 9150666019036560490540) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 1157562556476244038) (lf 14027448465) (lf 14027448465)) (node (lf 62129722466349) (lf 1108013059601661974) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 8855337977568157040698) (lf 12685107357) (lf 12685107357)) (node (lf 119311441748167) (lf 7748524298456525225992) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 7453376408669798318116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 29140078370853) (lf 9371846788543219826704) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 9372063002007264231514) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224371956382669815962) (lf 8559982882616152113166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 8707755023276515573828) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550791341) (lf 9371765731446508404766) (lf 12550791341) (lf 12550791341)) (node (lf 51132458688581) (lf 141302814277654) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906709733) (lf 7453376399873705295892) (lf 15906709733) (lf 15906709733)) (lf 3408153))))) (node (node (node (node (node (lf 1589382) (lf 3375389) (lf 1589382) (lf 1589382)) (node (lf 1523886) (lf 9298077834343338311710) (lf 1523886) (lf 1523886)) (node (lf 100344827939109294114897932) (lf 10805788698) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676933) (lf 9076689878363098628116) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908614) (lf 3391829) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322458773) (lf 7822230230848925761582) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027399313) (lf 1157560357721391178) (lf 14027399313) (lf 14027399313)) (node (lf 13429788191944845393964) (lf 1126034055449444374) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 119309428007049) (lf 954870333587488792) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 9372062984415078187066) (lf 12684992669) (lf 12684992669)) (node (lf 135804116164807) (lf 9224281838754483224584) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041811574325428) (lf 115459861659686) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1315079681447624741) (lf 8855364976076177129488) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468229559387750471) (lf 141302814277665) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 8389369941) (lf 7453223274187839537166) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 9224471022924181962820) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 92918464454791) (lf 3309863) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390243469) (lf 9371729708147047514152) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 1157560355171254308) (lf 130306960629901) (lf 130306960629901)) (node (lf 6912794663) (lf 738675003700232214) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 3162467) (lf 114908697059465) (lf 114908697059465)) (node (lf 104465954168998) (lf 8855364992568851546158) (lf 104465954168998) (lf 104465954168998)) (node (lf 119860996235458) (lf 76974940848136) (lf 119860996235458) (lf 119860996235458)) (node (lf 8523751503) (lf 107762474844186) (lf 8523751503) (lf 8523751503))) (node (node (lf 981886983952629915) (lf 1116999922052169780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 8120901705) (lf 1062926485121318924) (lf 8120901705) (lf 8120901705)) (node (lf 136905775440087) (lf 8707809049979369701414) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 96218610196615) (lf 9371702677753190219800) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 1157560353292206088) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054863) (lf 9224263827654508593166) (lf 6376054863) (lf 6376054863)) (node (lf 140204578889919) (lf 9224317903835385970762) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 7896125290236420390952) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302181903) (lf 17248600134) (lf 5302181903) (lf 5302181903)) (node (lf 136905372803303) (lf 1125991174495322134) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5704687637) (lf 3244399) (lf 5704687637) (lf 5704687637)) (node (lf 12416639129) (lf 9372080992216517935150) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 891787497707847688) (lf 134705007206611) (lf 134705007206611)) (node (lf 132507057856721) (lf 9224281848650087874586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117414157133615939732) (lf 1080980471888609364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 67626072694859) (lf 7305793435686459179020) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554777) (lf 115462009143366) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112241189) (lf 7526983236581629083676) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 10805690382) (lf 128107132035269) (lf 128107132035269)) (node (lf 761945) (lf 1098959680723664916) (lf 761945) (lf 761945)) (lf 3219847))) (node (node (node (lf 43432789811215) (lf 3342663) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 9372026945722454507560) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 1157559257807093828) (lf 7583965263) (lf 7583965263)) (node (lf 7315742795) (lf 1062958370958917654) (lf 7315742795) (lf 7315742795))) (node (node (lf 5838675991) (lf 3408249) (lf 5838675991) (lf 5838675991)) (node (lf 16845856923) (lf 8855364996966898057270) (lf 16845856923) (lf 16845856923)) (node (lf 9003002017000365523092) (lf 111059801817096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 64329148440629) (lf 107763145932836) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140627843104910) (lf 8855193839290336739344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 9150666041026793046100) (lf 178126521434181) (lf 178126521434181)) (node (lf 122610245001371) (lf 9529638926) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243696187) (lf 137453047332946) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 101716168319113) (lf 7527028273677414498334) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290627659) (lf 1157554856539291668) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105553) (lf 111060607123476) (lf 2105553) (lf 2105553)) (lf 3244301)))) (node (node (node (node (lf 11208351879) (lf 3522845) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 9150512888952648220702) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 1157552657918656538) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369543845) (lf 8707773011286746021908) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3490135) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1098979476296204436) (lf 9150404811357684154414) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 50033618231379) (lf 1157559258746617938) (lf 50033618231379) (lf 50033618231379)) (node (lf 130307497500845) (lf 7305649328194964455450) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822190145161560200) (lf 963877533915988008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9150512912042392404040) (lf 4228341791) (lf 4228341791)) (node (lf 1108007568621101266) (lf 9224317867551502254088) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827109511255) (lf 135251071254566) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 98967590600869) (lf 9298239956233342550032) (lf 98967590600869) (lf 98967590600869)) (node (lf 113812943986823) (lf 1157503178686709768) (lf 113812943986823) (lf 113812943986823)) (node (lf 14832853197) (lf 108861181181966) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245757) (lf 8707773038774536716358) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 110512261111943) (lf 3457321) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884133) (lf 7896026211044618059816) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1157533967026012198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 945840589646282774) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287311014) (lf 8855392014166615818286) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 78074452492296) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523669583) (lf 127553684439066) (lf 8523669583) (lf 8523669583))) (node (node (lf 15944730714125) (lf 1144021519950659638) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 9150512914241415659596) (lf 516145) (lf 516145)) (node (lf 14564384969) (lf 90169349013516) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371723990) (lf 9076843010646034153510) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 100617059360903) (lf 7527091320773662916632) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 10805673996) (lf 57729259970569) (lf 57729259970569)) (node (lf 6375989279) (lf 9002920913168100835342) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099733975230) (lf 9076897073632771997770) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1207006484530167821) (lf 3547567) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288703017) (lf 7896134297435675148328) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 14094180434) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905372803273) (lf 14093533206) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319253) (lf 84671522357256) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011597390000) (lf 8707908122574102265882) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 34636696870927) (lf 1144031966183538774) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 9150548944137946316878) (lf 2105521) (lf 2105521)) (node (lf 104575551798932480008470554) (lf 8707754992490189996044) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775325369) (lf 135253218738246) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 89464347826477860678565896) (lf 9371702679952213475356) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 1157533965415399438) (lf 128106595131529) (lf 128106595131529)) (node (lf 106390194915959185433296928) (lf 84672327663636) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3416479))) (node (node (node (lf 1216014783430656015) (lf 3457353) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1157540566243360838) (lf 5436448785) (lf 5436448785)) (node (lf 1941613) (lf 1044946171204288534) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 3506553) (lf 3691241495) (lf 3691241495)) (node (lf 4094074925) (lf 8855401025763917086774) (lf 4094074925) (lf 4094074925)) (node (lf 65426781003847) (lf 134149546344456) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270361) (lf 8855220860888101011472) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 9150666042126304673878) (lf 125908377215173) (lf 125908377215173)) (node (lf 138003407855771) (lf 1062927584632946702) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067032763) (lf 137454523727976) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128105521160329) (lf 9371720695450234617886) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410416455883) (lf 141298250317846) (lf 120410416455883) (lf 120410416455883)) (node (lf 942183) (lf 134150351650836) (lf 942183) (lf 942183)) (lf 3244303)))) (node (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 9372026940224896368670) (lf 11879686285) (lf 11879686285)) (node (lf 121509793849485) (lf 1157562553523453978) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986815079) (lf 8707809040083765051412) (lf 7986815079) (lf 7986815079))) (node (node (lf 82208726765350394861289480) (lf 3318163) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772698647) (lf 9150485876150976970798) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718215763) (lf 1157559260223012968) (lf 7718215763) (lf 7718215763)) (node (lf 1080994217999302828) (lf 9002749782979330211866) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6107160603) (lf 900827139401121836) (lf 6107160603) (lf 6107160603)) (node (lf 8523341855) (lf 9371900862525073948744) (lf 8523341855) (lf 8523341855)) (node (lf 1777753) (lf 81373255860236) (lf 1777753) (lf 1777753)) (node (lf 69826975260727) (lf 9002893904764476096550) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125356406571173) (lf 9372080975723843518480) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393151111) (lf 17248092168) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980353237) (lf 129751902421006) (lf 16980353237) (lf 16980353237)) (node (lf 9445872510601273245884) (lf 8560235114981610897478) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 110512261243017) (lf 3506477) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719399) (lf 7379535391378320605224) (lf 3288719399) (lf 3288719399)) (node (lf 44535523139655) (lf 1157554857747251238) (lf 44535523139655) (lf 44535523139655)) (node (lf 1908841) (lf 747687700647411734) (lf 1908841) (lf 1908841))) (node (node (lf 188437) (lf 3228009) (lf 188437) (lf 188437)) (node (lf 3825655833) (lf 8855401021365870575662) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 666607513118081032) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584177088205996078) (lf 137449289236506) (lf 13503584177088205996078) (lf 13503584177088205996078))) (node (node (lf 86322065875085) (lf 1135017070347386952) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788214909369626001440) (lf 8855401037858544992332) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711885013) (lf 108861046964236) (lf 16711885013) (lf 16711885013)) (node (lf 1144050110474928310) (lf 111063828348996) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1035927981531660455) (lf 9371873814539030609944) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1157536164304470028) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070879) (lf 8707809036785230168078) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 9224416987425234813010) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112711552966797) (lf 3260741) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703081) (lf 9371873823335123632168) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728646) (lf 17248911468) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9150666052579048063176) (lf 16509747222) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 98966516727957) (lf 3178869) (lf 98966516727957) (lf 98966516727957)) (node (lf 1531963) (lf 8855392017465150701620) (lf 1531963) (lf 1531963)) (node (lf 134705007206597) (lf 90169080578056) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679251) (lf 9224434971037418749978) (lf 7852679251) (lf 7852679251))) (node (node (lf 86441664369572614550798358) (lf 7526956208386795044880) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 9150666037728258162766) (lf 1630403) (lf 1630403)) (node (lf 121510733439131) (lf 666610811652964366) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854496202495295672) (lf 129755928952906) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128104447402149) (lf 7600959364060951412764) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1157559254183215118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105567) (lf 9076491719979493965844) (lf 2105567) (lf 2105567)) (lf 3547567))) (node (node (node (lf 113809185431687) (lf 3195211) (lf 113809185431687) (lf 113809185431687)) (node (lf 11363464596172608667668) (lf 9371864818334892130348) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027448525) (lf 1098987169387544646) (lf 14027448525) (lf 14027448525)) (node (lf 59930564993069) (lf 1044950569250865174) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1253401) (lf 3244411) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 9372026953419035902006) (lf 8389107741) (lf 8389107741)) (node (lf 65426780905495) (lf 7748515291257270468616) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781667380) (lf 137449960325156) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1319065) (lf 9371765723749927010320) (lf 1319065) (lf 1319065)) (node (lf 1026937276696404162) (lf 9372081014206750490710) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9224371956933029675162) (lf 7231817309306648477710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 138555311210682) (lf 135256305746036) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8560118005452542083208) (lf 9371729702649489375262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119860593516738) (lf 141300800765974) (lf 119860593516738) (lf 119860593516738)) (node (lf 1876163) (lf 7453367392674450538516) (lf 1876163) (lf 1876163)) (lf 3440913)))) (node (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 7600842277067709333544) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323533) (lf 1157536165915082788) (lf 130306155323533) (lf 130306155323533)) (node (lf 843847) (lf 9224434967738883866644) (lf 843847) (lf 843847))) (node (node (lf 79724190736521) (lf 3473761) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 9298077843139431333934) (lf 65424633159703) (lf 65424633159703)) (node (lf 12470512453668972429395) (lf 1157560360003092588) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7584178255) (lf 7748380193164053757978) (lf 7584178255) (lf 7584178255))) (node (node (lf 120409073885339) (lf 927848737299611694) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325179) (lf 8855419050058031251528) (lf 17114325179) (lf 17114325179)) (node (lf 5973401625) (lf 9395421196) (lf 5973401625) (lf 5973401625)) (node (lf 113038991888536552793096246) (lf 9076689888258703278118) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1324114368627277863) (lf 7526983234382605828120) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 8486430125394151096454) (lf 1157540562082611208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980353181) (lf 7748515294555805351950) (lf 16980353181) (lf 16980353181)) (node (lf 8523833439) (lf 9076843028238220197958) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 900812294652502150) (lf 3506485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702671) (lf 7527172394363048755240) (lf 11879702671) (lf 11879702671)) (node (lf 43435743043599) (lf 13154656324) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129453998121) (lf 945847186716147734) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 679959) (lf 3178861) (lf 679959) (lf 679959)) (node (lf 8120639529) (lf 9298239972726016966702) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 8707529810309797806088) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194665) (lf 8560181047596826542106) (lf 7584194665) (lf 7584194665))) (node (node (lf 121506572230797) (lf 1144026468625399884) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564833) (lf 9298239989218691383372) (lf 1564833) (lf 1564833)) (node (lf 16711884953) (lf 129751768203276) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950812216) (lf 134153572876356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1384489) (lf 9298275989428408090648) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 1157559254048997388) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587343) (lf 882786895388655636) (lf 17114587343) (lf 17114587343)) (node (lf 2105597) (lf 9224471030620763357266) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112161730035853) (lf 3211591) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879702673) (lf 9371909852132142661672) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378695822) (lf 1157533969039278148) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9150666052579047833768) (lf 945863679390810134) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 116560313417877) (lf 3211639) (lf 116560313417877) (lf 116560313417877)) (node (lf 138001394393243) (lf 9150485880549023481910) (lf 138001394393243) (lf 138001394393243)) (node (lf 9003002018649834406084) (lf 7231871349203642138632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 7526983229984559317008) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 9372062995410194464846) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 7453151216593801478158) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979451) (lf 127557442535506) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 128105521160359) (lf 9371900838335818137628) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 17248190484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105565) (lf 7748380189865518874644) (lf 2105565) (lf 2105565)) (lf 3293449))) (node (node (node (lf 96217938911367) (lf 3342667) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 9372026947921477763116) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1157540566511796298) (lf 14027432137) (lf 14027432137)) (node (lf 68726792233005) (lf 1126027458379579414) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 9150485882748046737466) (lf 16980091067) (lf 16980091067)) (node (lf 135804250415315) (lf 8560181037701221892104) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982748884) (lf 9224263839749136498724) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1315079681447624741) (lf 7600977371862391160848) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 56630687899719) (lf 9298276037806919712880) (lf 56630687899719) (lf 56630687899719)) (node (lf 1810525) (lf 8707556835206096961550) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 8560235113882099269700) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12483674284) (lf 7600959365160463040542) (lf 12483674284) (lf 12483674284)) (node (lf 59928551710789) (lf 141303082745878) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443580645) (lf 7748524305053594992660) (lf 16443580645) (lf 16443580645)) (lf 3424537))))) (node (node (node (node (node (lf 9597689991) (lf 3391773) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 17248239642) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676901) (lf 9224263830953043476500) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764486) (lf 3424597) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 846777897163456660) (lf 9371756733043346669614) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16174948497) (lf 1157562556744679498) (lf 16174948497) (lf 16174948497)) (node (lf 139104396091565) (lf 1126035154961088534) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 828750302635262088) (lf 963877532842246168) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091053) (lf 8855355999663247949896) (lf 16980091053) (lf 16980091053)) (node (lf 135804653068487) (lf 8560235080896750436360) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040562678857908) (lf 127554489745446) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413531813) (lf 9150512881256066826256) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387799623) (lf 141303082745889) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8389369933) (lf 91268994875406) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792886373586534460) (lf 9224480030123436720196) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110510650499207) (lf 3326247) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304007577765) (lf 7527082322370501181480) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1157562554194542628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577798375) (lf 747682203089190934) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3195235) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 9150512897748741242926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119861130453186) (lf 7748263089678137262088) (lf 119861130453186) (lf 119861130453186)) (node (lf 8523751471) (lf 108861986488346) (lf 8523751471) (lf 8523751471))) (node (node (lf 119859250954395) (lf 1135014320561684532) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325167) (lf 9372081006510169096264) (lf 17114325167) (lf 17114325167)) (node (lf 5973286937) (lf 1125976880844029964) (lf 5973286937) (lf 5973286937)) (node (lf 136905775440055) (lf 9002956955159259398182) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 127005338443943) (lf 7527046284777389129752) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 1157506477490077708) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 7748542316153569624078) (lf 8523604055) (lf 8523604055)) (node (lf 140204578693311) (lf 9003056054142271029322) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 42334217707533) (lf 3440961) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780697969049742) (lf 8855355982071061905448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 13557309514) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835915945) (lf 13153894422) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 9371765743541136310324) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 909801896485765128) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856689) (lf 8560235090792355086362) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8117414157133615939724) (lf 1117009268907638868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515697) (lf 8855392031758801862734) (lf 1515697) (lf 1515697)) (node (lf 50033349713947) (lf 7453376395475658784780) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 127556637229126) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 57727112241161) (lf 7600770212876601507868) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 17248141326) (lf 114912455598217) (lf 114912455598217)) (node (lf 761937) (lf 1107966880112623636) (lf 761937) (lf 761937)) (lf 3252619))) (node (node (node (lf 43433863553039) (lf 3375433) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879653521) (lf 9298275998224501112872) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 1157560357318737988) (lf 5436465169) (lf 5436465169)) (node (lf 1007723) (lf 1098987168514752534) (lf 1007723) (lf 1007723))) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9150512902146787754038) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003002018649834291348) (lf 115457848393736) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727597867093) (lf 108862657576996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 999903581619609742) (lf 9371702673355143708688) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521466949) (lf 9298239993616737894484) (lf 178126521466949) (lf 178126521466949)) (node (lf 138003676356763) (lf 891790796242731022) (lf 138003676356763) (lf 138003676356763)) (node (lf 114248139091603013227069530) (lf 129757942218856) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 128105521160357) (lf 7895963155152276619294) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486246156383649867) (lf 1157559254585868308) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1712289) (lf 115458653700116) (lf 1712289) (lf 1712289)) (lf 3293453)))) (node (node (node (node (lf 13355835527) (lf 3359007) (lf 13355835527) (lf 13355835527)) (node (lf 11068316686594672459788) (lf 9371873817837565493278) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871749) (lf 1157554856941944858) (lf 130305886871749) (lf 130305886871749)) (node (lf 9003074085041038983332) (lf 9002920916466635718676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (node (lf 1098981675319459988) (lf 9371765740242601426990) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5839167571) (lf 1157560358258262098) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 7748371185964799000602) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 981891932425502760) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9298086864632337252424) (lf 4228309039) (lf 4228309039)) (node (lf 1108004270019068102) (lf 5682236762817187397644) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827109511223) (lf 137450094542886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1026919682631073957) (lf 9372026932528314974224) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023060679) (lf 1157506477221642248) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353243) (lf 111060204470286) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 9002920943954426413126) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92919001391241) (lf 3506473) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 8855256902879259574312) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1157536166049300518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781927) (lf 1044919782924828694) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638256168252850316) (lf 3342691) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252682399910) (lf 9150539919346505515054) (lf 135252682399910) (lf 135252682399910)) (node (lf 64327135158293) (lf 7453124191697502322696) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523669551) (lf 129752707727386) (lf 8523669551) (lf 8523669551))) (node (node (lf 85837127663781805736280084) (lf 963877535123947578) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499761) (lf 9298086866831360507980) (lf 499761) (lf 499761)) (node (lf 16711885015) (lf 91268860657676) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371723958) (lf 9224434977634488516646) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 127005875364007) (lf 9371765728147973521432) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877828) (lf 9396297740) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967070935) (lf 9076707889463073259534) (lf 14967070935) (lf 14967070935)) (node (lf 1153061709118423230) (lf 9224480033421971603530) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 95118293082253) (lf 3178821) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 8855364989270316662824) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 14093918290) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803241) (lf 15570108438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 117108525703317) (lf 3441009) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 8855364995867386429492) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 7305604282303086018568) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011328954544) (lf 9076843004048964386842) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 52228882915343) (lf 1144046259834699888) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 9298122896727891165262) (lf 2105505) (lf 2105505)) (node (lf 104576584825608357357961242) (lf 9224263826554996965388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238745) (lf 137452242026566) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97318121824421) (lf 7379472334386467536924) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 1157536164438687758) (lf 128107132035209) (lf 128107132035209)) (node (lf 1827037) (lf 7305604288900155785236) (lf 1827037) (lf 1827037)) (lf 3449251))) (node (node (node (lf 1216014783430770703) (lf 3490121) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64325255864357) (lf 9297969755648862617644) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965257) (lf 1157552660871446598) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930667) (lf 1062960569982205974) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 4094074909) (lf 9371909859828724056118) (lf 4094074909) (lf 4094074909)) (node (lf 47834326425623) (lf 135249057988616) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681428) (lf 129753378816036) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 270353) (lf 9371729694952907980816) (lf 270353) (lf 270353)) (node (lf 8412670172896167502018) (lf 9298239994716249522262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 138003407790235) (lf 1098956382188781582) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578660539) (lf 134156257230956) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6789194545579406164104) (lf 7527055295275178770462) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 981897982156300482) (lf 1318934) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 942187) (lf 135249863294996) (lf 942187) (lf 942187)) (lf 3293455)))) (node (node (node (node (lf 22541666230281) (lf 3260709) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906250925) (lf 9372062969021915398174) (lf 15906250925) (lf 15906250925)) (node (lf 130305886871693) (lf 17248321572) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274567) (lf 9003056024455457079316) (lf 7047274567) (lf 7047274567))) (node (node (lf 82209907429036952849072140) (lf 3375457) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424767508519) (lf 9298059828740921819182) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107619411) (lf 1157560359734657128) (lf 6107619411) (lf 6107619411)) (node (lf 1135039063399170220) (lf 91269800181786) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 6107389979) (lf 927848737165393964) (lf 6107389979) (lf 6107389979)) (node (lf 12819325111) (lf 8855401035659521736776) (lf 12819325111) (lf 12819325111)) (node (lf 5973401685) (lf 7305577262904345001996) (lf 5973401685) (lf 5973401685)) (node (lf 65428660084791) (lf 7453376409769309945894) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 1157532865501102088) (lf 127007486173319) (lf 127007486173319)) (node (lf 14832803997) (lf 134149948997646) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 8707809067571555745862) (lf 2089087) (lf 2089087)))) (node (node (node (lf 756688309946753158) (lf 3375413) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3154436111) (lf 7600896320263237877800) (lf 3154436111) (lf 3154436111)) (node (lf 5436465227) (lf 1157559255793827878) (lf 5436465227) (lf 5436465227)) (node (lf 66527500754985) (lf 11006148630) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221205) (lf 3260777) (lf 221205) (lf 221205)) (node (lf 8120639543) (lf 9150548926545760272430) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 81372987424776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503521123394619293742) (lf 9076680874462378754074) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 103914386186389) (lf 1144024269602144328) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564861) (lf 9298122895628379537484) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 111060070252556) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 115461874925636) (lf 2039929) (lf 2039929))) (node (node (lf 1035923583082487942) (lf 9371900836136794882072) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 1157540562351046668) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038159) (lf 9224317870850037137422) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 9003074072938827055186) (lf 1056893) (lf 1056893)))) (node (node (node (lf 94568470151309) (lf 3293509) (lf 94568470151309) (lf 94568470151309)) (node (lf 7583703057) (lf 8855392010868080934952) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 17248977012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579048063144) (lf 16778215446) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 116558702772373) (lf 3277173) (lf 116558702772373) (lf 116558702772373)) (node (lf 11585104751533025091610) (lf 9372026952319524274228) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510330671253) (lf 7231862342004387381256) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255365235) (lf 9076897047244492931098) (lf 8255365235) (lf 8255365235))) (node (node (lf 86441664369572614550798350) (lf 7379400270195359711248) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 9298239990318203011150) (lf 1663171) (lf 1663171)) (node (lf 138003542139083) (lf 5682263785514463297550) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 134153975529546) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824393) (lf 7822320292945868685340) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 1157560353694859278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1826977) (lf 90169885884436) (lf 1826977) (lf 1826977)) (lf 3383707))) (node (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 7896134299634698403884) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448521) (lf 1157559257941311558) (lf 14027448521) (lf 14027448521)) (node (lf 68727060930637) (lf 1098993765584617494) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13745439023113) (lf 3277179) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 9372062982216054931510) (lf 12685107381) (lf 12685107381)) (node (lf 103366625961301253300994070) (lf 8560172030501967134728) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641074869) (lf 7305793448880598712356) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319057) (lf 7600959357463881646096) (lf 1319057) (lf 1319057)) (node (lf 1026937276964839618) (lf 9150666044325327929434) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9224371956933029609626) (lf 7305604285601620901902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139654822838458) (lf 137455329034356) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8560118009301034123400) (lf 9371756724247253647390) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 115459526115350) (lf 1679437) (lf 1679437)) (node (lf 1892547) (lf 8707745989688981749780) (lf 1892547) (lf 1892547)) (lf 3457297)))) (node (node (node (node (lf 1188989886728896521) (lf 3211559) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992653) (lf 7822203205952626606120) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 945846092506480676) (lf 130306960629957) (lf 130306960629957)) (node (lf 843815) (lf 9076897043945958047764) (lf 843815) (lf 843815))) (node (node (lf 97316511015053) (lf 3490145) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512784544570728470) (lf 9371864819434403758126) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 120410953392339) (lf 1157560360539963508) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584178223) (lf 8560036932408750424090) (lf 7584178223) (lf 7584178223))) (node (node (lf 120409073901723) (lf 954870335466537012) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 9298239987019668127816) (lf 12819292335) (lf 12819292335)) (node (lf 5973385289) (lf 882782497342144524) (lf 5973385289) (lf 5973385289)) (node (lf 113039213249465437307715638) (lf 8707773021182350671910) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1324114369164148775) (lf 7895918115857467949080) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8486466154191170060422) (lf 1157552656710696968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087639) (lf 7748524301755060109326) (lf 6376087639) (lf 6376087639)) (node (lf 8523800639) (lf 9224434995226674561094) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 900812294652559497) (lf 3522871) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226791) (lf 7600959370658021179432) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 17248583748) (lf 6375989323) (lf 6375989323)) (node (lf 66527500509225) (lf 1044926379994693654) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 679963) (lf 3244397) (lf 679963) (lf 679963)) (node (lf 8120639513) (lf 9372026949020989390894) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 9076464691784659927048) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194641) (lf 8707755000186771390490) (lf 7584194641) (lf 7584194641))) (node (node (lf 103914386137229) (lf 954876383787122766) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105535) (lf 9372026965513663807564) (lf 2105535) (lf 2105535)) (node (lf 9150562459341049888920) (lf 134149814779916) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113643749955258445145505848) (lf 135253084520516) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26940786663461) (lf 9372062965723380514840) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906183) (lf 141296773808142) (lf 128107668906183) (lf 128107668906183)) (node (lf 14966972575) (lf 909808493555531796) (lf 14966972575) (lf 14966972575)) (node (lf 2105593) (lf 9224480037820018114642) (lf 2105593) (lf 2105593)))) (node (node (node (lf 918828892453732493) (lf 3227975) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686383) (lf 8855419032465845207080) (lf 16174686383) (lf 16174686383)) (node (lf 999912930287337614) (lf 1157536168062566468) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9150666052578913616040) (lf 1098986069003108374) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954862087519273109) (lf 3252619) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819325083) (lf 9371846809433940754486) (lf 12819325083) (lf 12819325083)) (node (lf 8117540287063797563540) (lf 7305658325498614562824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867123) (lf 7231871364596804927524) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 122608365592719) (lf 7895918111459421437968) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463857270853) (lf 9372081009808703979598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 138003676356819) (lf 8559955861018387841038) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732068411) (lf 129756465823826) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 128104447402121) (lf 9372026939125384740892) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 1157532866306408468) (lf 1663051) (lf 1663051)) (node (lf 1810593) (lf 9002758786880050085908) (lf 1810593) (lf 1810593)) (lf 3326217))) (node (node (node (lf 113810124955783) (lf 3391821) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025317) (lf 9372062976718496792620) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 1157552661139882058) (lf 16174948557) (lf 16174948557)) (node (lf 13429788193594314408012) (lf 1108015258624950294) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 101715094446217) (lf 3506557) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 9150512904345811009594) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415303) (lf 8707754990291166740488) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982748852) (lf 107763280150566) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 160531650773029) (lf 9298077826646756917264) (lf 160531650773029) (lf 160531650773029)) (node (lf 12027736550504854519879) (lf 9372063014101892137072) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6241869909) (lf 9002704740385986658318) (lf 6241869909) (lf 6241869909)) (node (lf 68727329235005) (lf 8707809066472044118084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12483674284) (lf 9371846796239801221150) (lf 12483674284) (lf 12483674284)) (node (lf 42336231399437) (lf 141303619682326) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241477) (lf 8560181044298291658772) (lf 15638241477) (lf 15638241477)) (lf 3473689))))) (node (node (node (node (node (lf 11208302727) (lf 3440925) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 7896134291938117009438) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323595) (lf 1157532866709061658) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547845) (lf 7748542319452104507412) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190414786694) (lf 3490133) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 7600878309163263246382) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8855378520966094717072) (lf 1157552661676752978) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057627309) (lf 90170288537626) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 972878685320454292) (lf 954870333855924252) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091037) (lf 9371864833728054919240) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061571270) (lf 8707809033486695284744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 129753513033766) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 9371873810140984098832) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 141303619682337) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389369885) (lf 7453232281387094294542) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245805) (lf 7748542346939895201862) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 92919001325703) (lf 3408169) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577741) (lf 7379517376979811090472) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 17248337958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257863) (lf 10334978070) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3228003) (lf 114908697043081) (lf 114908697043081)) (node (lf 135252682408119) (lf 9298086850338686091310) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 5460875831733246869512) (lf 1744981) (lf 1744981)) (node (lf 7583948847) (lf 111061009776666) (lf 7583948847) (lf 7583948847))) (node (node (lf 119859250970779) (lf 1144021519816441908) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325151) (lf 7822347340931912024140) (lf 17114325151) (lf 17114325151)) (node (lf 8120901657) (lf 84671790792716) (lf 8120901657) (lf 8120901657)) (node (lf 140204310192311) (lf 9076743931454231822374) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875314855) (lf 7527055291976643887128) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 141296639590412) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054815) (lf 8560199055398266290190) (lf 6376054815) (lf 6376054815)) (node (lf 140204310257855) (lf 9076843030437243453514) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 42334217805837) (lf 3473729) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 9298077839840896450600) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 17248632906) (lf 114912858300559) (lf 114912858300559)) (node (lf 128108608430249) (lf 13288128534) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 9371846808334429126708) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 945830694041600008) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011597586640) (lf 9076743924857162055706) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8117414157133615890572) (lf 1135023667417153620) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515681) (lf 8043744299713359953998) (lf 1515681) (lf 1515681)) (node (lf 67626072694811) (lf 7748524300655548481548) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775456473) (lf 129755660517446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 57727112224777) (lf 9371657643955939688476) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 882794047180668942) (lf 128107668906181) (lf 128107668906181)) (node (lf 729169) (lf 1125981278890541076) (lf 729169) (lf 729169)) (lf 3318163))) (node (node (node (lf 43433863667727) (lf 3408201) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 9372062974519473537064) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 1157562556342026308) (lf 5436448841) (lf 5436448841)) (node (lf 876619) (lf 1126008766681628694) (lf 876619) (lf 876619))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 9371873831031705026614) (lf 4094124085) (lf 4094124085)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 111061680865316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270367) (lf 7379472327789397770256) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 9372026969911710318676) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003407855819) (lf 909805195020648462) (lf 138003407855819) (lf 138003407855819)) (node (lf 114248065300118170422165562) (lf 134155988795496) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 128104447385737) (lf 9371702681051725103134) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246157188956235) (lf 141297579147286) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9445732885817342951584) (lf 127553281785876) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326221)))) (node (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 9371900839435329765406) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 1157559254988521498) (lf 112713566560397) (lf 112713566560397)) (node (lf 1892455) (lf 9076707892761608142868) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3359067) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 7600959373956556062766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 63228026200147) (lf 1157562557281550418) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135039063399366860) (lf 8560027925209495666714) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 50029859676187) (lf 1116999921246863400) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 9371873840927309676616) (lf 4228309023) (lf 4228309023)) (node (lf 1108007568621101254) (lf 78074720927756) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440279095) (lf 7748515307749944885286) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 125355869667493) (lf 9298275985030361579536) (lf 125355869667493) (lf 125355869667493)) (node (lf 118210990497927) (lf 141296371154952) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832853149) (lf 115458251046926) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 9076707920249398837318) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110511187435657) (lf 3522857) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 9150404808059149271080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1157540564095877158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15503777959) (lf 1098962979258581014) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850312) (lf 3178857) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515577) (lf 9298113871936450363438) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 7748272096877392019464) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523472943) (lf 134150754304026) (lf 8523472943) (lf 8523472943))) (node (node (lf 85837127663781805736280076) (lf 954873085252239432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499745) (lf 8855392030659290234956) (lf 499745) (lf 499745)) (node (lf 14564384921) (lf 7748380185467472363532) (lf 14564384921) (lf 14564384921)) (node (lf 1144050661371592886) (lf 9224480013630762303526) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 127005338427527) (lf 9371846792941266337816) (lf 127005338427527) (lf 127005338427527)) (node (lf 99135754527527676485877768) (lf 17248124940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14967070927) (lf 9224281842053018107918) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708849987774) (lf 8707908153360427843666) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 112710479126669) (lf 3195205) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703085) (lf 9150512894450206359592) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 17248698450) (lf 122609439694991) (lf 122609439694991)) (node (lf 132506789159081) (lf 15838576662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 9298086853637220974644) (lf 16711622825) (lf 16711622825)) (node (lf 119311307415701) (lf 8559982879317617229832) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913395) (lf 9224416956638909235226) (lf 7986913395) (lf 7986913395))) (node (node (lf 34636696838159) (lf 1144050657881211000) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 9371909873022863589454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 121510733439179) (lf 8560235083095773691916) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 115462277578826) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101716168335525) (lf 9297969746852769595420) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 1157552657113350158) (lf 128107668906121) (lf 128107668906121)) (node (lf 1827033) (lf 8559982885914686996500) (lf 1827033) (lf 1827033)) (lf 3482023))) (node (node (node (lf 87420906365063) (lf 3539273) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299813) (lf 9371765739143089799212) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436416017) (lf 1157554859894734918) (lf 5436416017) (lf 5436416017)) (node (lf 68726792478797) (lf 1098989367538040854) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5838921751) (lf 3187075) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 9371927874227233570870) (lf 8389107765) (lf 8389107765)) (node (lf 65426781003799) (lf 137448081276936) (lf 65426781003799) (lf 65426781003799)) (node (lf 13724936103172250681396) (lf 134151425392676) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1319071) (lf 9297969740255699828752) (lf 1319071) (lf 1319071)) (node (lf 954875284611965122) (lf 9372026971011221946454) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9224371956933029675210) (lf 6051225688587089690638) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139654890217690) (lf 135255768875116) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 8560118009301034123428) (lf 7600842271570151194654) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113263389532354) (lf 2105366) (lf 113263389532354) (lf 113263389532354)) (node (lf 194621209395302) (lf 137448886583316) (lf 194621209395302) (lf 194621209395302)) (lf 3326223)))) (node (node (node (node (lf 40133852274697) (lf 3309861) (lf 40133852274697) (lf 40133852274697)) (node (lf 12684992677) (lf 9372080983420424912926) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323589) (lf 882795697723179044) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047274535) (lf 9224416953340374351892) (lf 7047274535) (lf 7047274535))) (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 9371846805035894243374) (lf 34638307581975) (lf 34638307581975)) (node (lf 7718232147) (lf 1157562558757945448) (lf 7718232147) (lf 7718232147)) (node (lf 1135037413527748780) (lf 7305658335394219212826) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 102815008792731) (lf 963877534184423468) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 9150548940839411433544) (lf 12819325103) (lf 12819325103)) (node (lf 5973401673) (lf 8707529812508821061644) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 7748524314949199642662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30239724216359) (lf 7526974227183351070744) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 1157533965012746248) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980353229) (lf 135249460641806) (lf 16980353229) (lf 16980353229)) (node (lf 8523833463) (lf 9002956972751445442630) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 900803498022609030) (lf 3391797) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228243471) (lf 8855274917277769089064) (lf 4228243471) (lf 4228243471)) (node (lf 52232104534087) (lf 1157560355305472038) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528037642313) (lf 11140382742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 679957) (lf 3309929) (lf 679957) (lf 679957)) (node (lf 3825639449) (lf 9371909855430677545006) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 7305577260705321746440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584173789402480686) (lf 7453376403172240179226) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 121506572230805) (lf 954875284275494988) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564857) (lf 8855419052257054507084) (lf 1564857) (lf 1564857)) (node (lf 16711885001) (lf 115458116829196) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 127556503011396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981128999046) (lf 9150548914451132366872) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 1157552656979132428) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587351) (lf 693635708220522516) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 9224435001823744327762) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112160656195725) (lf 3342661) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879702701) (lf 8855401018067335692328) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 17248993398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8855486620552901755048) (lf 891820483057057814) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 954862087519273109) (lf 3342709) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107355) (lf 9372062981116543303732) (lf 12685107355) (lf 12685107355)) (node (lf 134705007206549) (lf 7453223270889304653832) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986896979) (lf 9224470999834437779482) (lf 7986896979) (lf 7986896979))) (node (node (lf 86441664369572614550765582) (lf 6198817656675055681552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 9372026966613175435342) (lf 1728707) (lf 1728707)) (node (lf 121510733373595) (lf 81373390077966) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827377979507) (lf 135253487173706) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 128104984289447) (lf 9371846795140289593372) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 1157562552718147598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1810649) (lf 91269397528596) (lf 1810649) (lf 1810649)) (lf 3178761))) (node (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136852) (lf 8855392013067104190508) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948559) (lf 1157560357452955718) (lf 16174948559) (lf 16174948559)) (node (lf 68727060930605) (lf 1126015363751493654) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054252200188107210772) (lf 3391869) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 9372080996614564446262) (lf 12685107373) (lf 12685107373)) (node (lf 103367511432038939215151126) (lf 9224254817156718952456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 8560172045895129923620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 7822320286348798918672) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 9224362949183415074970) (lf 7748326143371455447054) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 137455463252086) (lf 2072701) (lf 2072701))) (node (node (lf 8560118009301034107016) (lf 7527091324072197799966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388921925) (lf 115457378631702) (lf 44535388921925) (lf 44535388921925)) (node (lf 15436906690) (lf 9224254823753788719124) (lf 15436906690) (lf 15436906690)) (lf 3375385)))) (node (node (node (node (lf 1188989886728962057) (lf 3227943) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15906349229) (lf 8855220874082240544808) (lf 15906349229) (lf 15906349229)) (node (lf 121509793800333) (lf 1157552658589745188) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798663) (lf 9224470996535902896148) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059469) (lf 3514795) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 7822347324439237607470) (lf 135802102669479) (lf 135802102669479)) (node (lf 981902380739748034) (lf 1157562559563251828) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8523751527) (lf 9002758790178584969242) (lf 8523751527) (lf 8523751527))) (node (node (lf 102265185861787) (lf 963877534721294388) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819292319) (lf 9372026963314640552008) (lf 12819292319) (lf 12819292319)) (node (lf 8120901717) (lf 891789696731103244) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672215) (lf 9224281855247157641254) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1324114369164197927) (lf 6715371531134182948888) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8486466157489704943750) (lf 1157554855733985288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376087631) (lf 8560181040999756775438) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186634616894) (lf 9224471024023693590598) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 7896107275837910876200) (lf 11745419407) (lf 11745419407)) (node (lf 5302214671) (lf 13288128545) (lf 5302214671) (lf 5302214671)) (node (lf 13282160193960348811304) (lf 1098969576328445974) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9298276001523035996206) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530389) (lf 9224038644374604775432) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194609) (lf 9002902905366661087258) (lf 7584194609) (lf 7584194609))) (node (node (lf 6936696433977169445004) (lf 1135020368882270286) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548473) (lf 9298276018015710412876) (lf 1548473) (lf 1548473)) (node (lf 1794139) (lf 135249326424076) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 137452107808836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31338833174565) (lf 9372080980121890029592) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125705) (lf 1157515273717448718) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587295) (lf 945837291111366676) (lf 17114587295) (lf 17114587295)) (node (lf 2105585) (lf 9224480056511715786868) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1171471) (lf 3260743) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 9150666016837537234984) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 1157552660737228868) (lf 5436465229) (lf 5436465229)) (node (lf 893035) (lf 1126007667169984534) (lf 893035) (lf 893035))) (node (node (lf 2080579607) (lf 3277175) (lf 2080579607) (lf 2080579607)) (node (lf 16845889723) (lf 9371864823832450269238) (lf 16845889723) (lf 16845889723)) (node (lf 9003002018649834406036) (lf 107761266884616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306159669) (lf 7305658340891777351716) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 855771900802187406) (lf 8855148803294062952464) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1459212463857270853) (lf 9371909876321398472788) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 122610245066907) (lf 9224038647673139658766) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727731871803) (lf 134154512400466) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97318121808009) (lf 9372062967922403770396) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 945844442366623764) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777873) (lf 107762072190996) (lf 1777873) (lf 1777873)) (lf 3178765))) (node (node (node (lf 113811198697607) (lf 3490125) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 1157554860163170378) (lf 14027432081) (lf 14027432081)) (node (lf 13429788193594314407980) (lf 1126029657402867734) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 119307280490633) (lf 3359103) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 9150666026733141884986) (lf 12685058205) (lf 12685058205)) (node (lf 122609976631495) (lf 8707773004689676255240) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135043461982617780) (lf 108862791794726) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 160532187643941) (lf 9371864802941729341456) (lf 160532187643941) (lf 160532187643941)) (node (lf 1468220762757857351) (lf 9372081028500401651824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369947) (lf 9224065669270903930894) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 9003074065242245660740) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1425580) (lf 7600977379558972555294) (lf 1425580) (lf 1425580)) (node (lf 59928551710733) (lf 141303753916438) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241445) (lf 8707754996888236507156) (lf 15638241445) (lf 15638241445)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p40104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e45ee8ae90f7e2bcc129868f0cd624ac2f185e10b8e146429186c115da2b7446683670f9a17dc414838d0396004c1e950fd8f721efc57982530f7a2bd415d87bb0d1e1a4486c866b0f62178c1a6834b11ca23a43e687cf119a20ac36081cb08e2004c4b990fb80a202c287cc6e50a3e160c39f90f5896e22744714bdd84661efc3dd868f07ea1a4410290d90f721ef457a8af715d22f745f084cb0992324c62f86e721ab43d41b24bdd8f722ba43de8af507ea1eec57b87bf0caa189432e860f07420d9c5ee826b0dce1bf48618c9f0cca43525eed0f717ba3fe48618c6318ce199451c88a30f82203c0c050f786ba43d642b90eba04e0602119c7bf0f761a443de8349068608cc37e8ff9030a0a12874d03d0339215640b881991262152119c7b921d21efc3dd8691069208cc875417b983e317c0bd87c990321f241b242338f721ef457a8add0a461efc579846d0f7643643358af70f620d2c19e86e70572324c39f86530c52239461a87cd119a1b041198255151a25cc1228071218d43a63dc892b21d243ce32385f6a1d31ee449587bf0f761a4434790e921b21ef457a8af70692324c37390eba0f22b12874c7bd0f76178c2f086fb0bee0d9c32390eaa1b31ee43de8af50f7e2bcc49587bb0bc6178431986390c6e28c456e90d90c021a4434786fb21d20d9c1e850f18c5e17da86cc7b90f7a2bd43dd8af70f7e2bcc31c8a31069243c4348907921b143c63dc87bd15ea1eec57b83490686181414390d8a1df239c47d50ed828e2742875c3d121d31ef43dd834b069217dc37e862f030a07ba873c2850df943960158002a1c71b6c14450e18c72314286fc2830df9437626c86faa1b7161c09850d9958a435e3738c54a1ab32746318c9f0daa1864869c36121a317bc42690cf91de228a866c6e7050e2b12865ca8d0d4e2b9a864c5e1069a0d2408350c78f72431649580029913322405d8bfa9fdb0ff47f647d791de1f5a861c7bb0f721dbc2b58c04a06720948198382a18309c40c050bf8f7e1eec34750bd8f7216ec2f350bb84be06140f650b98f6e14642ce85caa16f14643db82b5061a1c44199873d211e21121cfc353073d429e23d90a6a11b423409850b58ba6116a859c33d0ba6058a858c5fd06e942960b890a4a15f0d5c28450a58b1e4292856c83704f142ae0b882f9062a0d3a854c5ff0321429e1b383d2a14b16bc2f3509586a211d42d790a1212a179c1f5853106e9428e1b38591084d42862c4858b06e9427e1f58454a13b210c199509b8d76184435a509588ea42542f3509986a20dca84bc18503ed417682e872ca12b0ed422a509386a60e2c0015091a0ba1caa450c7d31141423e3e688e4a11b172c40288f9112d42162be859d210909ce1848272a11705c42cc80530289421628a848b0b9612d444b889d91f2220a43fc7d1113a172a419c5850cf6083c2018833113e21fa47fc90111fd09ce17382b106664214139508991f220da843c1f5001e0f62842c83711f2210a60bcc19182e0d3a841c5fd06e5420626c8286a0ff05cc82f85e1069d41f60988279100e41ee4738838a0f3061483bc2fd050d41d631485f6a0e717e42fb507185fa097c1a7506f8c0a182c212410582e60412836c36707b541ae2cb8792a0d3003c001506784f6073c0c8506381a6418c06d504d86a24132832c2cd20c714d482f506182e614e4084505f82e604220afc16f0632057a3f4c7e911e221ca82ec5f50c5a18ac82dc0110005406e2f7901b0335416603687eb10b9415e7e18872a09f0bcc8275055903e1fae46e87eaa0a7182c2fb505186aa0fca41fc901107d0e661a98398a09f1ed42c383330262210c47c8804a09b1324251504b91f2232a824c8dd11e5411e1a883b70731411610c8054a08718242fb48bb91de22ea820c28303252a763df87bb0f722b0c55e8675153928e636885ee946f178c1a6834b00a202b2519c7bf0f7a28e45198637146d40fe817838090c3224c430503da00e206a816c7bf0f7a40b23e4c7c910ad40ee1f490399fc60e0281bc7c9104940d6412838520671f24431503191e21fa2815c43b205540be430889310452bc63df87bd0c7618f4578502d8c7618f45b5502b8cc63fc67f885ee90eb237443a50298cbe17ba813c7c9103140963df87bb2031408e1aa840f06e9407e3df87bb203d2b8e35786a515c522064498880a04301145dc501f84361a4280ec5ef2037207447888a4a03310343475017838605fa80ac235033d404e1d28380980b3014808c0b917dd403e3de87b906920cf4151872ca01b0ffc7ff500b8be21efc3de85e30bc2189c1e9865ca013131c37d500791de203a802c7bd0f760d241a186fd1ff20a12801c8ef0fbd400626480da9fff198c7fec7c707cd3fee7e288749ff31ef43dd84cb0df53fde04d8005010d3fd638b8ac09fe71c445ad4ff1915621e41f44fef87f63fb61f38feb9fba0d8243cc89310f11f1e43c85ef0f8e22aa7f4c00d00053f9e1f48fe5870a3f8e7e588729fc30fec7efc3e706ca3f764388fdb91de21327ecc7bd0f72140c3954fd78522067a604cc0901722fca7eac29b03393f4e00280029fa30fec1b24fcf8bde0e147e6c8a51f9723c442d47c58f8a3f2645385ee95031ef43dd8a81154a1b9c5534fc78a121caa7e2c8dd114d3f0e478881c9f83178c2f0838707a1) (ReplayFast.packedGroup 6 0x6641afc7bd0f761bea0ccc2330e0a06ec1fa886700260e842f084a706ce429c630835f109a213c3e087c310361f640cc90c695cf03d45fd419990ce0e8411987b9001a003c1c5801d17a230cc573806503314316433801304661ee43de8af50f762bdc49585e30bc2176c1a6834b06921b6c37286e715d22b141b390a709ca03442178003001a003c05790bb00a91c16433801304661ee43de8af50f7e2bcc3dd8af71256178c2f085db069219dc8668a6f21f625cc382842f07b60f4c01f80530c6627448628aef0dce2b1483490baa18b1ee43de8af512561464576838f00052bbe3dd87b915ee0bcc2c387bf15e611c412a816d0f7a2bd43d8834d15dd2e163dd87b915ee0bcc2c387bf15e611c412a816d0f7a2bd43d8834d0dca147c577c73f11c623943e587cd100a1fcc44c812f012a172c086814d00be42cc4fc47058f721efc57987bb15ee19dc53790cd10ce004c3de8af50f6217842ed834d06920d0c1ac836715d21b9428f85830e0a18cc39f88e30f96220c25c80bf021626b406391028e0b1eec3dc8af706ce2ba43de8af50dca0da43df8af310ce004c33b8a6f06960d240fb81850e0a1aec649486784661ee43de8af50f7e2bcc3dd8af70bc617841a5834910ce18cc31c8a3115de2e7c1ed81f70cee19d43058a6f15be06141b38ac50e0a1b9c5d04aef8f721efc57987bd15ea219c31c8a31005643120a8c7bb0f722bdc3d885d3069a0cf42c382f30b9604bc1998151021a05844fc486784661ee43de8af50f7e2bcc3dd8af70bc617842ed834d06922e1433b867514de2b7c86690ff15de10bc01f805100a625cc4e8816d04aa161c17983310fe21f2c402812f026202fc87e8866a19b1ee43de8af50bc20d2415e90cd2223417c4d650ff8f721ef457a8ae90f762bdc37290ff173a2e84883c5fb0df543fe3dc87bd15ea2ba428f87bb15ee1b943d8873f11d21f3c41588e50f9a1fcc3df8af3170a19d456f867714de08cc2f185db06960d0c87f8331085e08bc1b483cb02ee324c0e58705030a28c2198c03f00a225cc0b68330970b08cc3dc87bd15ea1efc57987bb15ee1ec45cf8c9107820f2c87f9107119a1f3447290cd170a2ba4372851f0e7d2e163dc87bd15ea08cc5cf90cd19220f041e587bf15e643fc88388cd0f9a20a46308c6f0742129c5c285190a4e26b40198a310392443e311910d8706442e1b191099fb62162866c2bb057a28c401989ac970b08cc5cf8c9107820f2c3dc87bf15e643fc88388cd0f9a23943fd8b850f7a2bd43dd8af70f6217842ed873f0e7a1b6c37390cd09ca2b1407c80cf1359441e11987b90f7e2bcc3d885e30bb6174c360846908c611c456f8ae712e610bc04d845aa1ff094c12a8a31006225ca86cc5e10692417a866c70704661ee42f085d319220f04637850f09e62bb2577c2330f721efc57987bb15ee0d9c56f8675173e0f2c6484867821a08cc3dc87bd15ea1efc57987bb15ee1ec42f185e10bb60d341a180bf09ca050c36d89d10e7e43b409588e50cee19d43e68a6f15be1fcc217805112e60954198c471013108ce3dc87bd15ea1eec57b83490686436411986050bf218048668c9284671ee43de8af50f7e1eec2f085db0d1e08cc198851f0a46149c5748add135a0d9c26d84dd019e1bf2198c2330f7e1eec34790d90cd61ee43de8af515ee1ec42f085db0ba643fc05f83310db61b943738ae9158a136c06780d106b210341b389ad13a22b740b5858705e6219c3e5880511ee04b43c1810d0ae22bbc880c5470a9231ea433c7b90f7e2bcc23687bd15ea0af40b587b10bc2174c3fc886711c603dc1d6873d09e61c1c2858aec866343fc05f90d90cd61ee43de8af50f7e2bcc3dd8af70f62178c1a6834b220227440b4858705e643b43c2833105760af447b88fd146226b43e587d111962024360813108da11c401f8add12e600cc0585101a1fe02fc3df87bb0d1e1a4486c866b0f721ef457a8af30f62440439f88e311ca23ac3e587cd0fa223dc46687ff220e26b40b580fb002643ec4b9825508e21b02883c7bb0f722bdc3d880cd01962ba45628583220b0bbc3c25101857a0ae44d680cb158943fe11987bf0f761a3c34887b90bb60d341a190ff2202440e4e88053028d440686c866b0f721ef457a87bf15e61eec57b87b10bc20d341a4858705e61e1487688f706620aec15e87cb146226b4465810b0d8200cc2368adca1ff1ee43de8af50f762bdc2f085db0db61b9426f8ae8a1db0bcc2c3873f0f0a172647185c791f223da119c7bf0f761a3c34890d90cd61ee43de8af515e62bdc3d885db069a0d0c1198a310576094c2e380bf0b9243fc39f88e311ca1f2c3e688f7119a1b042e284710f0a25cc179805121d943fe2e380bf0f721ef457a85e1069a0d2487ec52717bb041c4d645c98b8e02fc3dd87b90f7a2bd457b834906861b6c37382891589171e3dc87bd15ea08cc51882bb09121efc3dd868f0d22436457b87b10bc20d341a490f915d22f7487e85c70e7e1b9c56285c921fe43ec4b98015135a033c08550fb8bc60d341a590faa1ff1efc3de8b8d173a13243fed00b0ca917263dc87bf15e6094c3de8af50576436433587b10026072c414882b0f9a1f3c46687fd0d821724236847101f62b744b9802f1359171e3d887bb0f722bdc3de8af521b212241198a310576)) (q (ReplayFast.packedGroup 6 0x5ee02f848906b20acc0b587bf0f7a1eec3dc87b10ba60d3419e8161021a0cc41d8886510d221ac3ea87cd0f9e223c3f988cd11d2025c360898d16fe2df45b7817b00ee1cfc24e877b0efa2d5c5bb859f0a990cc61a887bf0f7218cc38286370c7a0cc453147058c660d443df87bd0f722df431d8a6706630664119c00b000506661a583491fa607d20bdc05f056605ac3df87b90f621fcc4228097066626341868075157905463df87bd0f761ee43d885e10bb62bdc5798af503322b7423685230c6e1c140bd8ae9135a05ac15e833114de093c33b86c1119a1f343fd886902a203ec41783b082a3054401f87b915d226b40cc8add0bc60d341a58013002e02c44b941518f721efc579819915ba11b43de8af50c6e1eec57b833114de19dc3d8824f0d82233c3e7889b108e23343e687fb11961f2c418880502f608cc64c86e7158a0bc457489ad057a05ac382852306920d0c1078177051e02fc06880f702a22742198c7b915d226b40bd87050f7e2bcc3de8af503322b7431b82330f762bdc49585e3069a0d2c1a4834315da1b9c562833115be19d46488bdd051e08bc0688a8d0006015c009801b015e28c400590ba97bb1efc3de8189030a1972546c2330f721efc57987bb15ee19d45cf87bd15ea066456e86371922161457489ad057a05ec382852308da1ec41a5833d007e2f74360824904a609545468a3112e6077404d824497bb05ac2f085db119623343e587cd10fa1fec20180fb105f0d6405f84e486631ee43de8af515d226b415e816b03322b7429187bf15e611b45ee882f007e014c02889d112e6095419887f10fe61fd43e587cd0f9e20143fd88471136054407c482f97ba1ee43de8af50f762bdc57686e7158a2ba44d682bd0f7e2bcc0cc8add0c6e148c23682330bc6176c1a58343085e08bc1ac8177030a0ec4518886f04a6072c3e9882e95db1ee43de8af515d226b415e817b0f7e2bcc0cc8add0c6e148c23682330f762bdc3d885e30bb6326439f867511d22b7c3e7886b17ba0ec45768359085d2f763dc8ae9135a066456e8013002e43ec4b94ae98e0a1ee43df8af30f7a2bd40cc8add0c6e148c11987bb15ee1ec41a5834317ba431486480bf019e033456289d105de0ae439f8ae911c608bc3e581772159431638287b90f7a2bd43dd8af70dce2bbc5624bdd82f61c143dc87bf15e61ef457a819915ba18dc11987bb15ee17842ed834d06920d0c5378677192232643738ac5019e1394147810b0bfa2e160f3818e82f71c143dc87bf15e61ef457a819915ba18dc291846d0f762bdc3d885e1069a0d2436d817b0bf61bf45c28a6f049e19dc17886c1119623343e587cd11ee23943c2873f0b0e0af44e889ad01a2041a5c2c17b0bf61ef43dd87bf0332194c37e86290cba1b6c38282330f720d2c1a4834321760614009822f15da26b4577c0cf21912bb601f87b90f7e2bcc3de8af503322b7431b852308da1ec415e873f11ca1f34574816b0fe62744026897304aa0262574c03f0f721efc57987bd15ea066456e86370a461eec57b87b121da2bbc33a897300a22b7a0bdc6db0e0a129c3dc87bf15e61ef457a819915ba18dc29182330f762bdc2f185db192219dc33a8a6f15be2ba4217803f00a2014c4b989d115de0aec15c8a31158a06140bd4ae98f721efc57987bb15ee08cc3de8af503322b7431b8c910cea2b7c33b8a6f0db61c1429185e1069a0d2426c8ae9007e0144029897313a22bbc15e8bdc95d31ee43df8af30f7a2bd40cc8add0c6e2f843dd8af70466324433b8a6f0bc2176c1a6834b06920d0c117814713a22f740bb87b90f7e2bcc3de8af503322b7431b85230f620af4062873f158a23a40c287cf146220ac129801b03951c163dc87bf15e61ef457a819915ba18dc3dd8af712562ba4372870506e6420c3038c928e0b1eec3dc8af70f7a2bd457486e50f7e2bcc0cc8add0c6e08cc49585e30bc2176c1a4870515be10bc01f8aed06be326433b8a6f00a2014c4b989d1170a0aec15e8a31135a000c013905e95db176c2f182330f721eec57b87bf15e6066456e870515be10bc01f87bd15ea18dc495834b0692324433b8a6f00a2014c4b989d1170a0aec15e82b9146226b4562818503ee219e01380028e0b19d41ad8c60833308cc3dc87bd15ea1efc57987bb15ee178c2f088670026066456f86750e0a2ba43728c991036441c1ed481b8f7a1eec30386fa8e0b1ee43df8af303322b7c23487bb15ee19d42c28867002608cc3de8af50f62178c2f085db069a0d0c40d83590e0a0f6431990c715da25cc12a86c111961f2c43e8403007e010c4e8814701a2136456286e719312bb63dc87bf15e6219c00985e3069a0d2c057807100e6432a4fcc185051d206e43380130bc2178c1e98705a18e1ee43df8af30f762bdc0cc8adf0cea219c00982330ba60d341a5834906860cf4006838f02ca41fc5fd8aed13f2039c4d6419990ce004c3dc892b0bc617841a6834b06920d0c19e819914621c148538003001a02bc83f8973002a26b2382c7b90f7e2bcc0cc8a3110ce004c3dd8af70bc20d24382867714de43ec4b9801522211c163dd87b915ee1ef457a8ae90dca1efc5798199146218e41198c9119320d7e2fd835e8333219c00987b91256178c2f0834b0692066431983d920d207d20ccc7050466431464c8c910c92) (q (ReplayFast.packedGroup 6 0x72c01989b10f7a2d043dd8b430dce025a0e5c05d10d61ee43de8b410f762d0c3df8b3d0bc20d341a481cb0dce1b945658b31030a29cc33b8b9f00b6034441341cb80ba00fc0bb87bd0f722d043dd8b430bc20d341a487c312fe210c4ec805b0b0e0bcc0c28acb057225a405f80c5039525a60b4907c90870d3402e886b0f721eec5a187bf167a17841a4804d14e619dc64c8b9f0c12064c141882782162f8c57389b08f87017404687c3030a01623e1c7bf0f722cf4238825502da017401f81770f7a2d043dd8b430f6217841a6834915960bbc15c80971362042c05f8279106e20e43e587cd0fe2210c403809506661f0c86d89d88f87017c3de87bb0f720d3409980cd21661bfc502814b181d025e3de87b916820ae43dd8b4305de05dc293809704eb1f2c41b8274812f1ef43dc8b41057224ec3d888e30e7e18cc4b2800280bb05dc43587bd0f722d043dd8b430f7e2cf42f085db069a0d241a180970c6e18e45838a490f8625fc02e816d104e06140c38acb05de25a40a389d912e2042c4d880c50d762f8a4b8c2b9002600cc4d88527018a03ec13c90890ff125a63de87b916820ae43dd8b4305de1efc59e8639149218dc583886b127602fc13c88370f961fe44b48013006626c429380fa92d318cc2f185e107b60dd426c86bb193125962f185e106960d24015908692c3003c0fa482780ba1ee43de8b410f7e2cf404b8637160e18e452487c312fe21ac3dd8b430bb60d341a18a730cee2ee464c80410c122764820814680bb1ee43de8b410f7e2cf404b8637160e18e452487c312fe21ac3dd8b430bb60d341a186e70dca2b2c598818514e601744ec80d1028d1f0e2f1834d069600c405840978f7221ac3dd8b43012e1ce63dd87b918a61de462c85c38ee208de1718c04812f3154628866d0f72170c56581770f7a2d043df85db069a0d0c36d8283028e276439c8a4902f60aec3dc87bb16860d0c2ed834d028e2764179858702d217841a487c312fe025c00980150397042c4d840978f7e1ee459e847104a61eec5a187b106960cf40e5882710521f2c3e688f70fe621143c280970666017c11b824515391f0e3df87b9167a094c3de8b410f62178c1a6834b0162004c01781cb136220ac29387cf11d21cfa39cc7b90b862b2c628886b0f762d0c3df8b3d0bc60d341a5818503ce29cc058805d12fd19b62ff87bf0f7a18a40e986548b8731442ff886b0f7a1ee45a087bb168609ac37385c30dfa32622e1c7bd0f7609ac62885ff0dfa1ee43df8b3d0f762d0c33687bd16820ae417786e704d631442ff81770f62258413a883710721f2c3e688e311f61cfc39c85c30a461e0458386d50bde064432388a50f86216c40e88a30f8221343de87b916821eec5a186e7170e0bbc62885ff0f7e2cf42f1834d0696195432981bb03ce074c1d080b1186a25fc0cd819d04aa0d8485b8c6307060edc63a49618bfe1efc3de860f0caa074c30e8c34929717bc7fd83e490d721ac495c601217d223e8708a4890d7223c13587bb0f7e1a5410287b90f7a2d045a18b3d0bc617842ed886b0dca2cc449590bf0be217e430184db12961cdc31b8b0707a23f6463290f71845252e60f90d518bd24ae3dd87bf04361a52435c88f0f761efc34a87b90f7a2d0459e886b03121a3a447c7bb0f7e1a543dc87bd16822d0c59e8acb105e1b9c10d886b8f761efc34a8205184242fc2fc86031926318c31b863910cb0d8442a817c905f1ef43dd86010df91df640288f90ff11dee00580ae8cbb149c876405d8252081433b804100ba2ee2198c7bf0f7a1eec3dc8b8116fa29f433a8051168105ee32e85f10cb501de0a880e500ee02fc15987bf0f7a1eec3dc87b10bb60d341a1817b0db60cc450b8a13142a18dc876873f138e23940a387cd119a1b04127825513d601344b0433182a203a42e9834d067a0cc40b2454d972e2e541d28b9c86630cc4001800517250ec6474824991a221aa0bdc15101ca01dc07480bf0ba60d3419e817b076209240b243b1874202fc3df87bd0f761ee41a48343142e284c50a8a0f0c6e1b940648c991742324c4fa85f90cba079c147424982a202fc07280e900ee05ec1d083310f7a1ee41a4834304920a3c0018005001a002c5cf8b971722181414d837317462e5439683a50c4a2e72198c7b90bc2174c1a983570a12252a124c151017e0394074807702f6092415987bd0f720cc45b480c915ad0cc605f87b90f6217842e9863718aa153436088cd0f9a21a447283b1075e1cf425983770e0e143c5af42498f7e1ef43dd87b9129a2dfc5be8b670dca3f4c5d040778f7e1ee42e9834d067a11b42378461142626345ab807702c905ee2f085db09ca0d4426f82b30f7e1ee42f185d3069a0d2c19e817b04920594509825304aa279c4b080af0046000a124c5e10bb613941a887bf0f720cc4509824904aa27cc4b0870580e2000a198c5e10bb613941ac87bf0f7a1ee419883b110d61f3c474870516fa092412a8ac100ea2642382c5e10bb6174c27283510f7e1ee43d8873f0e7a1c1c2a68b6f1fd2143a2a6c7bb0f720924127825304aa1534373899300ea2b0a2a6c7b906920d0c2a6807512e225a44fc89648a9b1ee41a48343150a29ac4fc8a2282f70d642e9834d067a15340bd81648a9b1efc3de87b90f62284c50a863707621b0443488e71199) (ReplayFast.packedGroup 6 0x1dfe219800285d3160c05f87bd0f721ec42f085db0ba6225c3e5888311ee12d43c184890eaa15bc5bc848b0a122dc208bc7bd0f72160c3d885e10ba60d0c17982e905e2277c5818a7d2116046c08b800316f228542d084330b96421444b8b710f96220c25a84890a1110ce3dc87bd0f7e2df42f185d308c611c45ad899100e61152197c4a70c06083c210840d06b20fd42c180bf0f7a1eec3d886e50a3e12e444188850f961f3444b88fb0f0a1dfc19782f305e21bec3d88c7519022eec334843307ca21c43e087df009510ce21984370b95083e253820f04eb0d44539420f94fe27d401887b90bc617841a58349217e17cc30285f907a2083c3728c6319260d6c31c82751481083e2f185e107a21ef43dc834b069229ac5918c5b18be18ec1d48a67041e2e5253fc9f50062129c3df87bd0f72178c2f0894d16fa1b945398c6306b62c7c1e885f9217d29ce301837494df1cf4383850e94d71ef43dc85e30bc20d641ad83d1164527d65358a6f13e9236e47888da94df1ef43dd85f30df529ae01887bf0f761ee426589f50be625344a8868f0cea32224fac1cb000527ae3de87b90c561cb24f3c7bd0f760a0c4e3c6090df9268e2a683ab134526c62f085e307a61efc3de87bb0bf605ec86f89d088db023400e43318f7e1eec3dc846d06622dfa42ac85506c520be31e8a62903718240c841cb80621ee42f185e106960d2440d81cb13ce27ac4fa83db141e271c417800f03ea24ec33a8c9118c22e7c61981c507562902417c1cb138e283c4fa881b13ce27ac018834b069220bc4d8828303ed271e30089c6905f000440d89e713ea072c50789eb00620d2c1a4882f136207dc0fa81a92085292663283fb190526c62f185e107b61ee449d87fd0cea26c46488a318c722902507c7bd0f76033406586fe935f178c2f083db0f7e1ef43dc89b9137a26c44d74a0580322e724fac35f039527ae3dd87b90bc617841a6834b069227ac00680af20be264c4df835f0f761ee43de8b810f7e2dfc2f185e107b62c9431b8017173927ae3dd87b90f7a2e043df8b7f0bc617841e9835f13622c924f3c0310f7a1ee42f085d306920cf4003800913ce17c430082a302a21cb44f58c570a1e272a4f5cc530f7e1ef43dc89eb0cea2df24f5c009000e1efc3de87b90bc2174c1a4833d0546314c0a8872d0cea315c28789d893cf271c0e549d98e222dba4e5c7bd0f761ee45c0871116e5271e3de87bb0dfa034437d477b8b961cfc8478898866319e453f41cb8662001400480070f761ee40e587bf16fe178c2e9834b067a091422d877a8663072c1a483310506418a198c031138e015c4958330938f1eec3dc87bf16fe178c1a6834b015e01c4039877b95861a9c5ae43318f761ee43df8b7f0bc60d341a58343016208bc4c98a7f008a19e45dc41cb86960d241a1833d0396035406d828320fe00c41a583430042015c495877a839700c41a58343066220bc06990d90042015c0e586090ef708bc629846d8f7e1ee4236465d86960d241a1833d000e41fa198c4cb10361b6c01887bd0f7217842e9834b06920cf414186f9019e0cc43bd800f0016142484882a702a219744e881f68cbb17842f183d30f7e1ef43dc87b102f624ec33a87fd056a26c452089d70cba26ba4d8c6370a9a317c4d1c3a718d91ff63df87bd0bc2178c1e9817b0f722c8c4de8a67003615323bdc7bf0f7a178c2f0834b069207b43bd87fd07b51dee1a4834b03da1efc3de87b902f624ec33a89a3164626f4533863b0ef5268e1a4834b03da24ec3df87bd02f61ee43d889a31482275c4d782bb0cbb18e432e49a386920d2c0f687b90f62148c31b8c1f18622e740e089cb13460af4876493b8f7e1ef40bd87b916fa26e45318b1f0c7a1dee00d8b9c866300c43df87bb0f720d2c1a48343000e26c419881ef0ef624ea198c00706920cf41518151001217842e98509000a0d340b280310f7e1eec2f1834b007a02b402d820506621a3c62943318f7e1ef40bd87b90cea0cc45b78a1314c62c7c078863d17f126c601887bf0f761ee41a58343004a015c49dc68f18a608bc236c6750cf629ea018c7bf0f7a1eec3dc893b006211b44b489b10bf6271c40d80030ef605ec32a900b0dfa1bec01280d100ad1dee3bd805706bf17ec3de87bb06be034437e49d18f7e1ef42f185e106960d240f683d30c52194a40dc4d91035271e1a18349006226c43de846d0bf61eec873477b8bc60d341a5834900461dec0f649b18f721eec5a180310f7a2d041a48343050e435c56549ad86920d0c840828492ff0f2c1b8497386ca21540bf49718f7e1ef431481dd0ca925a6018886b0f721eec5a187bf167a0d2c1a1822f14e619dc629488f8162210e7e980ac904f0a8c0a847c3802a2e72236c7bd0f722d043df8b3d111e00c41a587b912760d2413ac1f7041f07bc02ec007000500c643587b90f7a2d043dd8b430f7e2cf40188a490c720174539818f0cee17fc648405d8432017204bcfcd0bdd00c602e803f02ee1ee43de8b410f762d0c3df8b3d0f6200c4583852308da18dc04b8a73030a2b2c37382ef05721cfc13a88e283971ef43dd86fc812f093c33b82f1041e1b0482588308063017401f81770f721eec5a187bf167a072c009803112fe05b412a847101321fc43e58831012e2b2c0c28a730cee0bc410740978f72)))) (q (q (ReplayFast.packedGroup 6 0x284c3dd8b7f0f7a2df42f185e10b4216ac2d38b7716ae2dbc1c9850908aa12742b483eb16ce072c3728c0f029a2f4a3fec7b90f7e178c1a5834d015e26342f085d308ca11bc2358b57163e00c422a840f07a51f4e3dd87b90f7e2dfc3de8b7d0dca1b9c5b380cf15a91f0e3e9883c8eff0d2c1a48343067a41fc01f87bf0f721eec5bf894d0f7a2df42f0834d0692041c05f8003004e00a44058021000a298c0bd824f1426263415d8b8317f22f3c128814f0292413c605813313b91b062b987550f0115fe82f89b88a971ec42f185db100a23dc2a68785007e10ce335842e861731d45fe87bf0f7217842e98c8b0a1209562768b6e84a70af439d80fb11d6046644f87fe822f1efc3de85e30bc209541e981190bf205ec08b821b13a104662f085e304aa0f4c18580cb017e1efc3de87b9069a0d2c1978935163e2c8c58984331706324c3738ac701a2033c4eb89af057a152c5208253023225e405880af007e413c001806f00e227f41888a968a97095419785e10bc60f4c3dc87bd16460c2c2198c930dce2b1c3df87bb06960d240fb820f0c0a1a42219c255061617843dc85e307a60cbc3de8b23126a1efc3dd834b0692093c0fb81f50c0a10cc347869121f6083c1168979158e1b9c5dd808f04662f4a219c6050f7a1ee4591824f0f7e1eec5d086e7158e061434842558f7e1ef43dc85e30bc20d341a5834906a2180c12a83d906e2103421080b108662df4591899108e2299c0fa854b0d822e5c3de87b90bc6174c2bf8a7e8d831ef43dc8017137a1974001454b86920d2c3de87b90f7e2df42f185e107b22c8c1a680b1132211c453381f5173a2edc0478233179d11c631d8a048867180c1a885e30bc209541ec8371081a174c229830b04aa178c2f083d90c060d441b9834b069a0dc421080b108e210343df87bd0f720d2421981f50a961b0458f86a7152e06940d0877f087231d439b872d18ed1dfe3de87b919021cdc3968c828d831efc3dc8637131a15fc3df87b918ea2e5c373801715aa033c4dc457f875210e45cc454b98da10e463e44718f7e1ee45878b57130e18dc5ce8c93002e1b9c4d980cf15a110ce2f185e107b21ee41278c6d173a31f421c8b0f14a600644c342558c061efc3de834b06920954329817b0c52407c0f642558c06032c3de87b90bc209542a58b6884ab18cc06587bf0f721ec42f185e1069a0d2c1a484330afe21ac21090a701622d9c5af898908e2095436088cd0f9a23943e187fd057a1dfa3fec7b10bc2174c53747c38f7217841a485270eff417c4da457f8c060fd485f454d85e604c2219c0cb0c66180c2f084330a97429c85f44698f7e1ee4234845f16ad10ce2738351017e1efc3dd87b90f62178c2ed85d3069a0d2c5b38a73081a1084058898902da11c412a86c11196233c3e587cf100a226c2198b61094215bc2b88771021a046c4ed858705e604b2231c6e7220910ce2bf90b886171ef43dd860121ba1ef43dc85e30bc20f4c4d8832f06162c8a197c9a30a9a316c1d48c5e861726c41a583490616279c0fb430b8bc2178c1e989b1065d032e06586e5094e0c2c62a432f849e3142185c7bd0f762402127c7bf0f72093c31b882e849f1efc3dc8a31163d083e1a58349212d046631c87c2822f1efc3dd84628197045c1078583094e1efc3de87b916fa0cbc06589bd0a42152c06a80d90866046401f841500a6013c0998a7d1322093c3bf87bd0f721ec42f185d3069a42cc22a8a1516b616ac03181558b960254448889a823310cc3de87b9129e1ec42f185db069a0d2c1a18427028a04343bf87fd015a0fcc5ad89910232046c50a8b030b56018c18585cb02aa0ba444a47fd8bc642d23bfc7bd0f72253c3df87bb0692001400587fd033242ec231c5f90d2110ce3dc87bd0f7e2df42f1834d0696118c238843316b6264420a80730159152e3de87b9129e000a065c32f0f7a1ee44a78117041e160c05f80cb13be0bcc3bf854b000522463e787f48a970d2c1a48343067a41fc3dc87bd101628544ef85e30ba600145428b5b08aa0fac20a81210a95202e2f085d3069a0d2419e905f000a05922a5c5e30bb6109c1ee87bd0f7229ac50a8a8d16b60fac5bc810f0b42301c09684a91016152c3e98890951b0d2c1a48343067a41fc542c7b90f7a1efc5be8021000a00a401389911646299c0bd80630c762f3a535c5d3069a0cf40b0477f8f7a1ee408b894f094e1eec001877f1203180437d40cb8f7a1ee44a78a0f01962b5c37580030eff31d463185e30bc21dfc01483d28eff1efc3de87b916460e9c1d28ba11926009c0bd432f8f7a1ee40b4816b13be26f450780cb170e1bac56b4117841e129c3de87b90bc60d341a583510c0610841b9832f022e05ac0b689bd132200bc05841178f7a1ee41978351094e180c1b985e10692045c29089bd20be167e0148002896b20340aa42e99202203208bc32f041e10341ac83510b0602fc3d8811705d212d43bf85ca896b02fc107835106b210341978117094e180c1b984b50f7a1ee42f185d30b3e2de45358a150b5629fe2298b5a94d717841a4811900060354014905e8b3f1ef43dc85e30ba6167c2d08b5b142a11543e0c07d000512d62c180bf0f7a1ee43d885db0ba61f045bc85710aea12243aa84b50f061f7e87788848f831ef43dc85d3069a0cf42d081611429) (q (ReplayFast.packedGroup 6 0x2d5c04c8bf108722fcc0ff805107dd02663dc87bf01261dfc4dc809500de284c0058349067a0f7a04ac7b90f7a1efc5be85e30ba60d341a58349067a02bc003802500460594127817b14260f7c5fc40938f721efc1a5833d131a053c0498013000a0024003802b163e11bc04a86330132091455e40998f721efc2e9833d069a059450987bd16fa1dfc4dc82bd0a4e05ac01f87b1048e018404c8bbd0fe6052c3e6870711ca1cf204ac7bf0f72024c003834b131a004c0a7802b163e11bc1a481ef02ee1ee43df877f137205ac01f87bb16fe086453d82f1049a083404c883111f21fc2049c14f0f721efc4c6877f137209440498b1f002e02545c58b970f7e1ee42f185d308b6110c5ab40958f7e1ee44a687bd06960d240058199171e07b40a585ff0c4a194a049c14f029a1ee43df898d01961ef45be877f13720af4293816b0f762dfc3d885db069a0d241a189650c660d7c02f800b01262d5c2328311157a01ec50985ab012a0cac1268a7b21762b5437380c50e7e277447081430faa043425a40958f721ef43df8b7d0efe26e415e852702d600fc3d88349067a02543f9838f0f9a0c3c0ab43118f721ef43df8b7d0efe26e415e852702d600fc3d88349067a091c04a87f3071e1f34186815791ca054439e87070555024e1af800b00be053c4b286330f721efc3bf89b9131a09440a687bd16fa0af4293816b007e1eec5bf87b10bc201f403f8a13157a0c44123838f012a024c2e0846b01ea00c40ab90a7101a2d9c3ea86e511c21cfa1c7c7b90f7a1efc5be82bd0a4e05ac3dd8b7f0f620d243f987f50f9a1f3c47288470e7e0ccc37382f115aa42ec53d435f8f721efc3bf89b9131a053c12885e10bc60f4c3fe90b5029e1ee43df898d0f7a2df43bf89b90a4e05ac01f87bb16fe1ec45ab832d157a01941238bcb012a110421c87f5179a1f3c207889b006216142e5432d86960cf40d1c1a3048909463df87b90f7a174c1a6834b06920cf4006800f02ca07d40f68a130c4e17fc1c7865316de424c0738b5700c62ef20a7c7b90f7e26343bf89b902d600fc531801504a2053c49d832d0f9a1fcc04c809308ca017c5ab90930ff90cb612880150f721ef43df8b7d057a149c0b587b10bc617843fd882911ca03e417783d90c66072439e81950e0e052a177c7bf0f72174c1a6833d212600345ab8b8b02ca018c509414f8f721efc4c68a6304a21dfc4dc80150f7a2df415e852702d600fc2e9834d06920cf40028009000e0594509814f01321fcc3e687fb07be03e20a7c7b90f7e178c2e9846508b62d5a0a6cbdb01971ee43de87bf16fa1dfc4dc82bd0a4e00fc3dd8b7f129a0d241a180bf01960cb417982ef05e2277456a8a7b02660344845804d00622634235835f0026005c00a8b1f14c6259485d81852162192400789d0819702fc3dc87bd0f7e2df43bf89b9057a149c01f87bb16fe1ec41a680cb0b8a161c2c1858513ba2d9c018813301a2014c0278ad514f62634373824d029a42cc509814f0e7e18cc1af8017002a2c7c4b28a6286bf05ac07d80990ff6239c3f9414f82d6239447587cd0fa21fcc42287ff012a0ccc0a780f6829b1eec3dc87bf16fe1ef45be80d115aa1b9c4dc85e1001a001400590a7029a2c7c1af80171741032e3dc87bd0f7e2df43bf89b9057a149c3d880cb001a0014005814d0c6611a439e873f0e0e1b6c0a5883c88d302fc3dc87bd0f7e2df43bf89b9057a149c0b5803f0f762dfc2e9834d06920cf447188eb0f961f4440287ff0a9a03dc4ee813302c2284c1efc0e5104d072e5b380d115a905362f185e106960d240fa83d91275052e3df87b90bc2174c1a4833d0a1e0aac5b780e902a1032e05f87b90f7a1efc5be877f1372149c0b5803f0f62178c2f085db0ba60d3419e8165142605340a581cb01ce2dbc1c784550a12143c5ab87070a96032c2d0849d09922ddc212803107be11a463f8bcd211a0cc403189dd009a26322d0c77f0f761ee43df8b7f0f7a2df45b380d50dca04cc607814917a5032e05f87b90f7a1efc5be877f13720af4293816b007e1eec5bf87b10cd6045c0658013105e2d9a2a5c5e30bb627d47fc86010c0e10920e5c0bf0f721ef43df8b7d0efe26e415e852702d600fc3dd8b7f0f62176c2e98bf301ee20f43fc86db0f96201447b854d0f0227743aa81330aea2f9c2a48b7682971ee43df85d3067a0d340b28a13017e1ef45be877f13720af4293816b0f762dfc3d881cb081e16845b780e7177a03dc41e87f90ff61b6c3e587cd0a9621144ee813300a6013c5f38a7b131a052c12683328b431ee43df85d3067a0d340b28a13017e1ef45be877f13720af429387b10bc20e3c284850f09121c1c2d086db09961cec87a8b66910f1f4444345a18ba61ee43df877f13720cf41a6816514260e3c2f185a1216a4142417c0fb04a61fe4373882e871f1efc3dc85e3069a0d2c1c98009071e2d5c0578b1f131a005c0318b8a83971ee43df85d3067a0d340b28a130efe26e44a681cb107a039c5b783ef0bc621ae2e9839308b520f605f87b90f7a1efc5be877f13720af4293816b007e1eec5bf8bfd01ee1b9437387f916ce20be56a87cb01a220142a689dc8b431ee43df85d3067a0d340b28a130f762dfc3de8b7d0bc2142424e856916ce1b946078bd302922ff20a6c7b90f7e174c19e834d02ca) (ReplayFast.packedGroup 6 0x3945b78151093a142c2b987070e521d542fb832b0db61b9c26d8ad50c1626b2195c2f30b0e1e042e4873a851f02e4016402f85e6161c3d885db0ba61b6c30380cb0d8100b63dd87b90f7e2dfc179858702d225343de8b7d0f6217842ed8349068600b43e5880511ee00bc1c783df0cd6118c3c2878315aa1b6c372828f16ce02fc3e9812d1372149c15e80f70fee1fec3ea87cd111222641958a7b0d16000c201902509b6122422083eb093a2d5c5b785a30b9613d4232846106ee263458f8025022d11061c787bb0f721efc5bf82f3005a1f2c47b85870f620f7c3358783069200bc3de8b7d08c62b541a187850db60a3c3728b6702d2201405f812d080625340868003069a2ddc1f9810f142601f48594403821a1d5404987bf0f72178c2ed85d3084e15d4264910116ed0cae3dd87b90f7e2dfc2c38169005a1f2c4028349005e1ec43de8b7d11ee0f7c335846315aa0d0c17987850db60a3c05f854d012625342f1834d0696010419543df81262e9c5fd87b90f7e024c1a1834b005e08bc53d820b17d50e3e01780930f7e1ee41a5834300620e3c1178a7b0662011c5dc438f806200bc01687cb11ee20143dd87b90f7e2dfc2c38169012625343de8b7d0f62178c1a6834b06920d0c335892b08c62b5414780bf0a9a010c195c88f131900be01781318c0a407a017c131005a1f2c44187bb0f721efc5bf858701261ef45be85e30bc2176c1a68349005e10bc1ac836716ce1b9428f84b9062302fc0638107137100be01781310062024c5d382798f7e1ee44a68043131a00940014131805a1f2c47b87bb0f721efc5bf82f30b0e024c4a687bd16fa1ec42f185db163e04c45b386e50f0a19ac15c842f00620d6c1988c630dfe061413c42b98c160dca106c42b066200c2098c7b90f7e04c405f8279041a2b5406290c9137109e63df87b90f7a2df4127817b17f108360178177005a1f2c41887b90f7e06140e881e714f608343df87b9129a0662106c7bb0f721efc5bf82f30126178c1a6834b015a2634020824d041904c60178177005a1f2c41b88050f761ee43df8b7f05e6161c0b48093129a1ef45be85e3069a0d2c2a6814d15aa04c44c680ad000a09e40e881e7033109e63df87bd0076093c0bd80cf17c104c63df87b9011a01040988a7a829b1b9c15c827882630614577803c805f00b43e588050f761ee43df8b7f0b0e05a404987bd16fa178c1a6834b0162263407c8b6706221b6c3738ad5026215340208a7b030a00bc58f893b019e0532017c0930f721efc2f1834b069a02c44c687bb16fe161c0b4802d0f96201418886db0f7a2df43738ad502621534021896901f22d9c2f0802f20d904c63df87b901f22d9c2f1834b069a024c058898d10fa20143dd8b7f0b0e17842ed8349017e04c408584e513720d641b38031008611ac195840286231efc3dc802d0f9603e45b385e306960d3404980b1131a23dc40287bb16fe0bcc2c387b10bc20d243c087850cd60c4405f810b1372031456a8131005e0f6c1b3803100860cae1988b89030a005453141318f721efc1a683490bc202fc08589b9018a2b542f1834b012602c44c68b1f127604c40c2804114f50c463aa87b90f7e178c1a5834d012602c44c687bb16fe0bcc2c381690bb6174c2a6812d008604344b4842f06ce2c7c0a684d9099215cc645854716ed05363dc87bf0bc60d2c1a68093016226342f0834902162e3400b89b881f31ee43df85e306960d3404980b1131a23dc44188050f762dfc179858702d21ef45be87b10bb61b9428f87850cd603e42a684b900860d64217896881f31efc3dc85e1069a0d2405f80c701f104c63dc87bf0bc60d2c1a68093016226343dd8b7f05e6161c0b485e1069204c45c480bf002e03e608589b8805f1ee43df85e306960d3404980b1131a00b43e588050f762dfc179858702d200bc1b3803100864044097402f8bfe1ee43df85e306960d3404980b1131a00b43e588f70f762dfc2c387bd16fa1ec42f085db07a6189c32a8ba70082010c53d8969030a10bc56a866b08c500b63dd87b90f7e2dfc179816901261ef45be87b10bc617842ed834d06961fe4471802f15aa00b44dc8527057a03e407b8013017e031c0588b67131a005400b8a63163e0c440bb818514f6010419583db029a1392195c24d06b20d9c018846b10650c463d8834b06920d0c14781f7029b1b6c319873e805b1ee43df802f15aa238c4a687bd16fa17841a6834b06920d0c19e810720fe1f4c0678bfd16ce0a0c28f802d0576219c531402d869a0d242f081070fa62ff44fa8093174e0d2c19e834320fe1ee43de87bf16fa1ec439f873b005a1c1c4c682a70082054453d814d045e1a2c7fc402f8ff21ee43df87bd16fa0c444dc832b0a462c7c3df87b9129a0d2c1a48343067a167c83f402d805a00bc127432b8f721ef43df8b7d05721eec5bf86e70f62238c39d87070ff20c444dc832b21910d7e5b7871102a10cae3dd87b90f7e2dfc3de8b7d0dce09ac4a68349067a2ff437f84cb029a000c0a8865d05450c4615c81690a4e031407b415791a220aa0a7c7bb0f721efc5bf85870b0627740688b66829b1ee43de87bf16fa17842e98bff0a162762065c7bd0f76402204cc8450665024e04987bf0f72253400140958bfa194a049c7b90f7e1dfc4dc894d01260254006807100e6))) (q (ReplayFast.packedGroup 6 0x1ef45be8a0f13720af4293802f018e02fc3dd8b7f129a1ec42f185e1022e10bc1ac860709720dcc44183d90f9618cc471873e80ef031c62a402f8f721efc2f1834b069a024c058898d018e176c1a1802d13ba051c2f0834913ea2e840178a63002a15fa017c3430126176c1a687b90f7e00b44ee814713ea031c5dd85e3069602c44c68ba1011e2f4c01787bb16fe024408b8076818f0d0c04985db069a1ee43df802d13ba051c3dd8b7f0f7a2df437286e7039502463dc87bf0bc60d2c1a68093016226344a68ba1011e3fa45e940778bb6024c1a1834d0f721efc01689dd028e27d45dd8031129a0d2c64c822f0802061c631800306ea1324006830a805f00c404987bf0f761ee453d869506624082016c0930f761ee43df8b7f0f7a2df42f1834d06960d241a1833d005a01dc058907f131a26e4017803100862e2407a8017002a2e9458f8a6313ea2eec3738ad501221a541988bb881230d2c1a1820f030a192485f822e805f1ee43de87bf16fa0d2c19e8343069201dc83f89b9057a149c2f1834d012602c44c6802f0f762dfc17985870122031c37286e716ce2b5407c90a3163e24ec00b8b890296010405f89f914f5031e04885e3012600bc2ed842b0cd61ee43de87bf16fa0d2c19e8343069200b403b907f13720af4293834d0162263409487bb16fe1ec45d090ed177603d400b80150c6601045f28b1f14c629ec851820f01b902462f18093005e176c213842b0c0619ac3dc87bd0f7e2df41a5833d06860d24016807720fe26e415e8527069a02c44c687bb16fe0bcc2c381690f6217842e986db01961e1447b87cb112e238c39d87070a162dbc27784f1176a2e6c04885ca80ef00bc01687bb0f721efc5bf82f30b0e024c4a687bd16fa1ec42f185e10bb6174c1a4833d0026031c5b380f9021e26e429382bd0296083436d814d12d2428c2158427163e19ac26380770f0a43b447b824f0f96238c39d87070a160aac5b78007034e13bc279839d18d505360b487bb0f721efc5bf858705e6004c0638b6701f205340978093129a178c1a6834b0086210c4c6420d8f761ee43df8b7f0b0e0bcc00980c716ce03e408789b90f7a2df429382bd029602fc0628ad506920d0c144414d8f721efc00980c716ce043c4dc87bb16fe161c17980f90f7a2df429382bd0296031456a80bf06920d0c87188090fa223f440287cb11c61ee43df8013018e2d9c08789b90f762dfc2c382f301f21ef45be8527057a052c0628ad5005e024c3d885e30bb60d2c1a1873f0f0a19ac2158031066208bc0c2824f175e024c01785db0bc619ac21582790061052e0b4838e821f03e401787bb0f721efc5bf82f30b0e05a404987bd16fa1ec42f185e10bb60d341a583490686041c3e980cf017e2b54096880710121f343e8883911fa05343c281770cd608bc10640f9805e024c3df87b90bc617842ed85d3069a0d2419e810d02c2284c0878b770ae20cac4dc81070fa6152c2648bbb18c6320421383fd0061031e01787bb0f721efc5bf82f30b0e1ef45be87b10bc2176c2e9834d06920cf4372851f018e04340b08a13021e2ddc2ba85710eaa12243c088fb0f9a221418884b6818f1ee43de87bf16fa147c3dd8b7f0dca00bc179858702d2024c3d885e30bc2176c1a68349018e26e408380bf025a201c40487cd0fa2221447e84b90f0a0d64213803113ea10045dd402f8f761ee43df8b7f05e6161c3de8b7d0bc20d341a4802f021a03e4009814b16ce031c4dc8255020d031e28f8169057a031c1c7c0fb0efa04b212ac7b90f7a1efc5be814b16ce147c3dd8b7f0dca03e4017810d05e6161c0b48129129a1ec405f812d00060354402802700521f2c531824f11c60aec39f414b81f200bc3df87b9071e2ddc2b4810d005a1eec5bf82f30b0e05a404987b10bc617842ed814b09ba136c05f86db13ea04b421788090cd61f4447e878482971efc3dc894d0bc2174c1a68349067a000c002800902ca14245098b6f01ce26e408387d309b20c2a07cc7bf0f7200bc08680f902962d9a07cc7b90f7a1efc5be834b067a0d0c1a4907f13720af429385e3069a024c058898d0f762dfc179858702d21ec42f086e5018e03e409687cb100e1fe447187cd01f61cfc44280170c6612e458f835907b5052e3dc87bf06960cf41a18349005a41fc4dc85e3069a024c058898d005e0e3c5bb8569129a17842e9800304aa100c00a8a6312ca0944323850902962dbc0738a1288071ee43df85e306960d3404980b1131a17845c482ef0086429c4b442558f721efc1a5833d06860d2483f89b90bc60d3404980b1131a17842e98b1f1276005c1288b9b0a1209545cb43df909a0d921c7c53f071d052e2e9833d069a05943df87bd0f721784405800d001626e4284872b02950e3e01781290f7e1ee44a685d3069a0cf482881210f82059208bc66b022d0a3e1a4833d054618b4153402f8f7e1eec3dc85d3069a0cf40b08a13005e2ddc087828f0ede304a147c7bb0f721efc5bf8343067a1d543af82e5160100be3dd87b90f7e2dfc179858702d2024c3d885e30bc2176c1a68349051e0e3c4dc8107017e1f4c0968c0f101227d43e888fd0f0a00bc219438f805a1ee43df833d0ba60d340b080df14250cae3dc87bf067a174c016834d02c2284c3dd8b7f129a1ef45be87b10bc2176c29382bd01ce) (q (ReplayFast.packedGroup 6 0x1e5c27847f19f86213a3e7c79702a11f3633a80308f8b43441b247698cd215241f444f18ed21f144794197978a1f540cb819885df19947e7428f8f7e1ef458d8b750c7a29720ccc7bd0f7217842e987cc832f310c31285f50f7a1ee4278819905de0a3c3978c59100a065c61347398f7e1ef43e7419789ce0bbc2fa81990be21efc3dd8c51049e065c403880903f21a4462986bb0a961ce43f88c549013093c3df87bd03fe202c3e74807849e080440587f28fe3063c80241838386060a0cbc7bf0bc6174c23487f1032e1a942b48453149913c631287bd0f720d0c19e82e5040608c4404872f0522316461386650c1e067c4128841115a3144278880690131894613833d09ce0d0c172820118b23144404880b100e17d43ad819905de152a405c2050c1e1a8c35d838518a6216409888ef182a203c0e1817c901331441a58349002a1aec629813103de0bbc12748078bea1ef40cc82ef14661fcc31d863915f51f5619e8349054a315c3bf87d502a11fd646e88c30d6d1f563cb8c5889eb13d43fa8c7689eb13d43ea48058ec63142400cb5b154a1ffe3528b528c8f1efc3dc864715411f3614787cc8ffb1ef43dc801516e218dc58c47fb95c21c345a547f78f7e1ef45b5870d15d51fd663584ef17e11b063df86c08eff1dfc61347f3849e1efc3de854b0eb628cc57f863d15f1152e3df87bd0f76152a3f8c7bf0f76065c3528a610eb229723eacc8d09da2ffa3e9c86107091b0652b902d1629093e3de87b9002a093c360863b16451f4631c863b15251f3e55c8a1f0c7a2a423e6c5090e5d1f2e7f48bc48f831ef43dc801516e218e452d47858f2e315a3c1c8a90bdd1d8e3df87bd0ec62bc456c863915b51dfe62b829b17dd1d8e3df87bd145a28bc31b8a268ebf40740ce475d8bc2174c1a4833d0a1e1ca615583d48def2934527863714791b063de87b9049e299a1eac7bd0f720f5232ec7bf0f7a2a945518637151d191e5a786a516910f561ea86470e1a1c2c54446478f721ef41ea81510e222ada2e2c8730d6e170647888c08b5740d40cf45a18c6e29622cfc8ad0bdd15fe45285ee8a9b139c1c2454b96f6298431e8b1c85df17d42f185e105dd149e36a8c5689eb13ac62744f18bde1d8c3ae80168973216c1c044b58d4625ac03189f088df0e941b044698d5e1a9c00a44658f7e1ee45068a090d4a27ba231c5ef1f9a0e02230ca8f161e1a94584409381f60ebc049880088831bdc2fb443384c202b2201c6670d6a0f9443c88c687af16c43d743d595163fd455a438f81fa0362084c02702110dce1ea85df07ad0d7e1838790866311cc84f432f88f6162c2f3432b890602b20a3c171028d0c462fe897e8617180c1b842bd8b9a1744215420d8a5616d423a85e680ef0d1419b8076839709c46f041a786ae132c2514017802e069c00281ca834f1eec3dc89510006069c00b87bb0f721efc3de834d0bc617842e9834b0692003400583d302122c944df832f02f607b42ff86530c4a143c10641a78f761ee44a881a70005083e31190330339069e3dc87bb069a0d2400b85e1000a04244df800b041e069c2e9833d05462bdc5f780e916e6143c312900e841f1eec3dc87bd1702254400a85e30bc2083c15e820f0f761ee44a88003002e1eec3dc834d0bc617841a58349000a002c5ce83d903ea04245928a69003626fa177c003000a0f6215ec6370c722c9453490e507b1095611f8202841f005c00681ca834f1efc3de8627012b0edc04a41a38c563f620a5c40f00ad024e425886e802f1eec3dc81a70ba60cf400b80070012178c1a5845b048a083a00bc7bb0f72024c592834d0bc617842e9834b06920cf405789930296003c0848165137e285c00b8b8b00c20914561414b802a1eec3dc87bd1702024c59286370bc6174c0d18bcf18da052c63e845508762d720d1c5e30696024c3df87bd0ba60cf40bd845b0346083e3dd87b916ba083c00a414b8f721eec2f1834b069a02bc4c980150f7a2e040498b250c6e25445e78b9d02960cbc047860b06e2103c5db409384aa024a13ccb97011e2ec2049c7bb0f722d743dd87b9002a1ef42f085d306960cf43538ac3048a19740d58007001e26fc57b905d012509562f185d30716116a129c7bf0f7a0d342f1834b015e0094011817a84a31ef43dc86250e5508363dd87b906920cf410640938a1e024a107c6a715850836153809315ed072e3dd87b9034f2544001414f8bf6053631285f6829700543dd87b90bc617841a5834903ee0f6453484711649045e3049040821f0d4c1dc83708197181c06540938f761ee44e5809316e503e644f8808818f1efc3de80c681bb0d4c00140c78c4e1952049c0e917fd02462fb834b06861824300822e80ef18bc122402d8c0e17da00ac7bf0f72253400a802d005f0024001402d8f721efc4a680030f721ef43df8b7d0686024c2ed834d005a27740a380bf018e01dc50789b902d6005400987b10a4e094c38385e10ba60d2419e80070556143c1af401580ee00bc04987b90f7e00b44ee83430bb60d340a387bb16fe25343de85e3141e024437f84d9085e005408b40918f721efc01689dd0686024c2ed834d028e283c4a68091002b000c3dc87bf1372178c1a5834d012602c44c6825114c624ec00a82ee81231efc3dc83430126176c1a6802d13ba051c0688b67029e) (ReplayFast.packedGroup 6 0x2c0dc42a58f761ee444882a50b8631e2152c19500ce403c44882a521863162152c5e10ba6141c0ca833d06920a943df877f09ea1fbc2d5482b8d8220ac5e243df90b223bc1ef4897a2160e0244ad10906c122460ca8067201e06543e7c33d06920a943bf87cf18ad22262218bc490df3014419c2e3104b1eec3dc8770903b005462886bb18a51fce03385f68b5706543bf833d06920a942f085d30a0e13d43df8aeb02a21a8c2d547ef82a21a9457547ed80ce1ef43dc85e10ba63f1a3e8c3a50ec712a41b146f7874a0d722d5c77f09ea094a285c8410fdd119644987ec84a7188c2d5423789e60e120ccc5e30bc20dac1e841978bc617841b483d080cf0d2c1a485f500ce065c313862f0a15065e0cb8067035222220cbc199032e017c2fa85e30ba6116c11b884307e6301211bc19700be0cf41a582450406174c2f1845b033217d41a68237180a0fcc171846502ca094a232c625032e017c19e834b048a019c0dd860f0f761ee43b18c37190632845548aa7033619943ac882507d2210443d4253867a0d2431282a5032e017c1a58245111e1efc3de87b904a61d7437b870d15c5094e0cb805f0bea094c0014237832e017c19e834b048a07fc2e985e308b6019c0cc85f50be21efc3de87bb0f720d341a481ef03ea1f440988219030a02b437e8465180a0fcc001802b046a2aa45538aa30cba08da232c05f067a0d2c12287bf186230cc61a84650d762a0403089828fa3065c02f834d0ba60cf40b24763846a30da3aeca0d00c2261a37bca0b00c226122d0c7bd0f7216847f981508b431c2c38b8ae487ab11a41c4423787aa30c2033c2370c52019c62841ad85c61dc2033c2370c5e174c2f1819700be116c316806718ee110c37b838880cf08dc37b862f0ba618b42f0824f00ce06b43b187170a1e1682033c34d032e017c2fa8199046e18bc2e985e308b60e2442183f321660fbc3df81ff0e7228dc032806712be256431d89568def18bc31485f50bc617843f94237832e017c1a5833d048a08da1cac7370e350e263df86f7071218f431c8b0887131efc3de8b530c762c2a11bc199032e017c2fa87bf0f7a1ee41a681ff072a1d74313862b186e325411a873907120e4421f8c8307de0fcc51b90b3096a08da3aec395032e017c2f185d310de1d7461b862508b61f441c88c308ebb21bc1ca8199032e017c30785f50f7e1ef43dd87b90bc6174c8618c0508b60fcc4218aa907222a9c55183d50c4a05ec63b8ca119060e8434c875920750f560cb88430332430c30787bd0f7218c46368c9718fa1a643ac83e910e623c442d881d070a405427382910e5d0e560cc886f0eba0e5486183d4872b1c1c1ca43d58c4e0f541c687391066325a1f9c56907e5223e54387bd0f722aa43868aa48ebb21bc383875c90df21bc61348838cce0fa243ec5e30bb604c410c842e90df08d40cb484d8f761ee4423c5670edd211646288de8fef231447a439586920cf415543918f7e1ef450d8aa50c722a8a11bc015158218e45114199833218bc1a586270bea0d24285819700be0664317833d069609141018237033218ac19e862f06920a941ca819700be0d2c122839109ce189c43787298f7a1ee42348235186230dc61c8797002a2d6c31c8a52872b06642fa839500050e460cc862f0696189c2fa83490a160e440cb805f033218bc19e834b048a189c394838d08d21ce462847298722065c02f81990c5e0cf41a582450f7e1ee4234884487230664317834b0c4e17d41a483910a1700bc0fa4391832e017c0cc862f067a0d2c122862b0bc2174c1c8850b0c8d0e460cb805f0c5e0cf41a582450c56189c1a48389072216846188c95046a1ca23f9c05d07b106662f085d3033218b4283819700be1eec3dc834d0bb6220c3b8876f05c615c485984f50fe5018e4b6806313e51fce2fa85d30bc6065c02f845b07de18b431485f10f7e1eec3f981ad034a07e4348884d108e1f0422186a30fee31da423c44318d91fce0cb805f03fe211c51b887d140e01844c0475b8fe6093c351875a910706644418203035e22262fa80028ff71fec5a74883833218b427a81990bea220c0d78002909b1ef43dc8b4f16962b84426870d1935220e1a1833d05ca17842e981990c5a141c2f1819700be116c2fa81ff0c8e210c1f783f3146e0474423887d80ca019c4ae4199833221f239cc7bd0e711bde3df87bd0ded21f60cb805f067a0d2c12285d306920a942f08507105620dc11a886f87aa315a415c05f067a0d2c12285d30bc6116c2f085071886110c323475b8fe61ef43dd882b0eb628d431c8afc90cf06ec80d46c198f21b046504837906e30da426c7bf0f762d245a6867714e91f462218c2a8e731ce43e88a210c6e2862423c7bf0f722a84422cab30d462ada41bcc2b09d630ba2d0c7bd0b4220da421c43f088631a241ec77918e920e61fd8ffe8d8313ac64745a18f7a1b0481685a0832f065c5e285f5046520de3608b170c7228fa407c1810f9717bc867880e832f065c2fa87ca90671e5c1278c5090631efc3dd80150eb22d520cbc7bb0f72170c0cb482f8cbe1e0a415ca510c762c32414c80510b9209e3728a54901b1b44332877920521d9c82488a6897323c425c480b8d761ad2404c7bb0f722d345a78759168d201e81f819e8feb1fd442e480591ba230a278c6650daa))))) (q (q (q (ReplayFast.packedGroup 6 0x201a084c2cd02111cfe16390708e7b1edc39f41698f6e1cf2097c169025d04b60b4812c8f3f1ecc3cf473b8f6e1cea07dc16b01f503de0b580f68f031ed43c04869913e222a420c89f10d91f9e42087e68fbb21043ee47e591261f923edc8930fb5216e47388849097239c4344849918a2352423c8dd11791f8e46e87e2908723c445847d991e21f6241ec8ef11a520c647788ae8bdf22ac2f745cb9136172a415c8990b9520963cb86650c321ada404c3510005054e0b38152866316bc19847ff8c46067a1ebc7b907ad0d7e3dd835e886705d4219432b82ea0caa185c35106151fee1a890b08fdf0d4485047d58a62429a3e7c2c721751f061a890828f5f1eec83547ad858e41e2058c175016102ae0ba80aa815305d405440af82ea02ba0a1c17102850dc61a88370815b05d4056414182e2050209fc171027d05160b8814487df0d541f7416582de05920b0c16f02c11b363df86cc8d971efc36546c98f7e1b22363c7bf0d8d0dbe1a8836e86eb0d441ba44a186ae128224fc357093d0db61a8836c873b0d4c1ce439b86a60e6a251c3570945042e0b9810a820f05cc08343ed86aa0fb21f8c35507e11e4e3dd87928ea71ef43a947ab8f721eba3a8c7bd0ea11d3e3de874e8f53187480a416382de058a3c8c7b90f591e3e3dc87aa8f1b1ee43d4475b8f761e42336c7bb0f1d191e3dd878c86230d4418845078606422a199c3330b96228442444f5817638d222ec3331096212222bc09b00b10e260e1819c84a309447bb86d91ec10d36334861f09d6150c7f342518dae1b547b141ab8bde3f14461419788ba174422b40cb988613d40d587b901961eec3b78567032e019c2f185d308a6403c19e8251069a20941718161034214fc2738388835706ac62141ad87f60d820d5c7bd0196019c3dc84f50e5a0d5c2f185d306860cf428381ad0c8e116c1f982e5040606ac001465b8ef22b3a293c3570005141e06581ad032e13d412884e706ae019c0a785f70bf208cc30d8279114e0e1462c885b11e222943e0432d8da2315213cc6670cbe31fa065c4f5218613d40cb87bf0f761ee41a685e30ba60d2c3ea850708b60cb45e58c7918ee1e5c00b87cf12e21fbc05780cb18ea1de4637868f204a10844218279130d0cb61a4833d054e065c3ea852709ea0d5c2e985e30a0e116c1f7834b0cda1d6c1a1833d07e60b94100822f081e080c32d832d0005196e0cb80670f7e1ef42f185e10cb606dc00383d28fdf19b403387bf0f7a19544b889d08a4f0d2419e82a70a4d168633383e48a4f174c2f1850708b613d42f0850f0c36229c2d08ca11906149c33287ed8ff612923e7c5f90bf620f46374785870219767e5881089eb21bc62187ed0cba316427a87848eb7019c3df87bd0bc617842fc840d0ca625c41e9465d8a0e1f3c41545078fde1f520cbc1971885066645185ee832f141c0cc87bd0f72019c39584e70f760d342f185d3067a065c412876f201e0b8c29f856702c2114c0d083898c36229c1c2885b11e221cc4418c46834308fc005808a832f31442e985e30a0e0664033900f0c8e116c1ab85f70f7a1ee439584e70e5a0d0c19e87ff07e60fbc1728197040606843ad865d07111ffe2e985e308b6229c62c86650c36311c1c2885b11e221cc45283e910621aec62986010f8328e462a464786ae08ca283c7ed03310a9662780bb17dd06663dd87b903320a9442387c118b10a963238889054a174c2f0850718ae0d2419e82a70b4119762218bd68c8f06641aa823303590a962e985e308b61fbc0d6c2a5184d06663e082a500ce1eec3dc85e30ba6114c61381ad06ae1fbc4538c590bee1dbc2b58c570332139c29f8c090c36199c7f3419986ae12840cc8c510b421efc3de838911960684323865d0e161ffa360c7c707d214fc40e84a586ae12920d6c2a50f82309c2f185d308a61eec3dc87ef114e1b040d68808906f199c7f848098f82178c2e98453054a309c3f788a70d821eec3dc85db0ae21dba360c5e10ba6141c3df87bd1942325c36085a11696191c5a486390342292a3fec76f0ff714fc7f845a18b421ef43dc87fa8f83178c2e98343067a1d543e083571012230441b82e50406080411f845b07de1ff41ab806706960d0c206840f20a608ba3fec5d30bc2143c2f183d10f721ff4466844317aa2f244548797074a2c623fecc9517f21e5c27987fc919b174c19e834d02c6232c3cb8bd518222ffc6328149074a27ea465c7bd0f7200545ad8637161d230615285e30bc20d2c1a48c31186e1e5c00a86bb186604c40f7824f07a22246301902490130a943e085e30ba6114c44887ef114e2024273852705df186c1774809854a1f042f185d308a622443f788a71012149c30d866506ae0d2419e82a70b42320c3e383e90a7e1292404c61b0cca1ee45a787971012320a456c221040122a65ea84f31779229e4218439179922463de87b90bc617846188c37185a1e5c21c801516b61cdc31b8c35161e032c1e8483786ae178c2e983f30fde116a40ec4e71f9d202640483850a7e1dfa3e0c4f50f0a1f023fec7b90bc6178400a8b4f08862f3c3fe86bb07a2065c8128bd08f0b17842e985070bc61fbc22d87850f7222245a747ef80ce0d2419e82a70b551f062f085d30a0e0a941a58349186230dc41b8797103a1f0409881ee8eff3f8c1f445ab847e) (q (ReplayFast.packedGroup 6 0x2aee81b88b8957318042fb4ab185c622b2048c09101960d4c554c13100052a8e39b8718950705240364a2386aa000a50fc6650bdd28762268ad09437184430c8c94942f21841c0489183761aa6102817c87230a9c0db413186960cf4006800f0489031e40b817c812304c460a80cb06a607fc394809118aa0e4444880c718790e5636783948d4317842ed849d09b51a2e11a819a818f032c1c8835300ce17dc0ff868b07e2080c1a1833d018e159c2b482e4818f0e44065835300ce17dc0ff868b07e217e43948091112217842ed84db0d4200240078abd018e12a462740c7869604c41a481ed01960e441a980670bee07fc34583ef089a22440638a1c8d4314fc0ff820500ce313c36984a9142e205c0c0826b14361a842f786a90d3a005250dc7bd0f762a0a50bc881103212a44f58a1706c527ae36984a909351d76004839c8723032c55a83908e730d4c7e94729844207fa1c8c3910262032c1a980670bee17e41a5834903de178c2e980dd08b230141a4833d15561ca415189ea8e531ca45e246998eba327a06ec00d01b90e46065835300ce17dc30086030bf204c47f4834b069207bc03385e30ba6116439c800907360e8434c8c1b177e307c21f83908d33286c40087bf0f761ee450f839115522a9c5518c5f19261a6434f86e50dba2aba50fca1f038630b421f8bc0943f31f421f8bce94371efc3dc8a23143e1a8c50d473986960d240f785e30bc20f6c39c8c7d18622e745e78c1f038210fc50d475d8d9e1b4c65081a3191d018e0318bc117aa0a6c5de40638f721d740318aa88ebb1ee4234875c955f43441b1480195721efc3de87b910012ab63518aba8d5b21143c146a18d5a1a8400a4aab85c6080a127c3eb0add031e2f185e106960d2410d81ed018e0f6c1278c31046a2f3a127c7bf0f7a093c3528b6314aa18f45884a9f8f7e1ee45588aab0d462a7a541caad155e1b9c5414adf992e1e5c64a4add8d321a7c2f74adb801e07b252ec61314b92b66874817c95af10e4333861b15ab40e41f24ac183a22b3a55cc4690f7e1ef43dc8ab90d462b02568c41507dd2b3e00381b487ab0f5439c4acb874a2252563d1090701225644a8380958b18142fb4ac38c2a118a55ecabd173a070c5c84abd8382071c6184ab7800a00e255ac00f01b9031e2fc80c6828305040a282ff01b12ace2ca82f902892a962c48574954309743654a9d801e06e2549c5310a520e62547c3b521312a3635d86811517211c7e44a89978e2f242f34a878742195a542c25b01612a06275838494ff02f474a4a7d8be6000a433c867031529ee21c83e494eb1f9c43d4a739ae202f46c745c78f02171c84e4a6f89ce29ae25384a094d3139c253849e94cf15ac25249fb87f627ea51cc4f31471298e17e8257069d282e3ba87710b1a282a52ec7370c81296e25486f294b302dc6f04a57816e377a529c3ff07f634c2528c4a91bb9293e13186ca94973f242f7887510c2222a410c845104128d63148a3494830eac31f4a3f88760f9251ec3a7199d28e614d871c946f13ac1c14a3583a606d2519c3ab035928c61348086945f0794516c27d1035289e4388fdb1fa1288623f8432943302dc6eb4a178742139c1ce4a158a9a12824a8c29b12a1284e2538fd0917b0fec45e4a0f8946128427c89da941b1dd43b782fb0f25282e180879294130fa429f84a28987130c251488b8876222a156cec5017239ca154c2ad066e0aa2445c88b0701281e2f789f9903227e2502c3fb13fb3f242f78875103227ee1f3853f13f3128c4fac4a706c927ce263909893e30eec1de89db094a128c27f84c30bcd22f649a85ef0862206445e49ef8ad6128a4f3c4c50945277e27384a49373139c4dc49dd859e1d3a4edc5510aba179a4ecc52b0941275e2fe83b706e127463b98793066a1eaa4e5c29b071126fe26084a2937b131c25049b98a7e1292248cfc90bde21d440c8490813b027402a49b58176388a4d9c439129526c623e86ca935f11dc36549ad8d7618fa4d1c0bb1c89264e3a7817a932317ec2fb498d87961f024c4c0bb1c8d261605e8ea49307003c4a7497f877242624bcc3b3073525c631383b7073525b60e0817c92d7025c4af496988e60dc24a7c627129d257e21c838492bb10e41be49598d4e1a024abc0bb1c6d2546310819e929f0edc1ce494d812e0e0a49dc4a706e924d61fd894a925743440d649018bfa1f041b885290b22179a47ec3510bfa17da47dcfdd07c923e60e0901a89230d9424883e691ef0ea41c148f5852206ec0db48f387563332478c7370de123be21d8fe507c9239e16082a685c30fec2a28ffc85b70b6c17048e584fa073c40d48e38c16064a46fc47f015d0b86170834e91bb14ec06c48d58502064a469c59b060e051a468c0bb1c59233e20f8374919b0ffc024c08f0091232e05b8dd4918b071c0be48c3801e06d40dd817c918306ec0da48bd87360e841b048b1860a1e4a457c3a108620e6a455c7890ee522a61fd88a79fd60f92452c851108e1a0a451c351005922862bf88db0e35227e05d8e24913702f474b4899817638fa449c60b06e9222e1f283a107ea0dc2444c133024922161ff83e490df02f474e486d84d60602403c43b07091ede09980da8a4b136430383748127149404943898c2e0e2225ac6af0969024603380908f6b1ed487c47b38c46) (ReplayFast.packedGroup 6 0x1ee43dd876f0a7e018c41983e910ea3f241aec6cf18ad0d2e3dd87b919261de42e18c9686932c0c0da43438c0e17f419e80cb1612024403182790f761ee435d867518fa324c3bc8aed192e1dbc29f83e110ea3f244198a1a867b032c584806708621c6421f833d0bfa0d0c1a486bb0f9a2f3c1b48afa8693032c1a4800d14f90d261a1833d0c0e17f438c843f0862032c2d487bf0f7a2efc5e78bd307aa0dac1dc882717150d0e19e84690862032c426813110110cf603180910f7e1eec2f185db084a0d0c018833d0d462cea1a1c5e30bb61c6421f80cb161217cc2f085d307f63fa4544433d9612178c03185db012210943e680150d5616a41ae860d0e3210fc2348431019609e403387bf0f7a1eec3dc834b06920d0c19e8a4516722a64098839b074210f43198c1706c220642f787570e12309421a8c228c67178c03185db012210943df87bd167200542f085d3038617241b08a791511172615d86db10a2206442385ef0d021d5c38482f102f22b2437c8b2f0b06147c3c085c90e7510f62f180630bb6024421287bf0f7a2ce400a87bb0f72317c1b088190bde1d5c3848c97192a10d6419876e86bb178c03185db0122109438c80cb161216a43df87bd0c6617ec0bd83c107422b0c3e685e300c6176c0488425087e10d421e8469086209e41a5834906860cf400a86ab06ba305c61083fb0db90d762f180630bb6024421282790f7e0d743bd8a4514aa0fec370435d802a178c03185db012210943df87bd0d420fec59c86dd06b91a8603387bb0f72178c2f085db0ba6318c5448779001a319c1cf86a10edd1dee3df85e30bc2176c2e9877b165e2a7c1fd8aac8ef71efc3de87b10b061b841fd8b39154e0aec28f8b870ef51b866318aa70dc21bac33d880e958710fc23484310f7e1eec2f185e10bb6174c00b884d0d46298459d83fb18322ab65448b95038229e611f8c2894bf018c62e80cb012209e42f085db094e136c1b181a310322baa413c1c7104e297a1eac067073604c41ea47cd8d461f3253bc6d30d9e31ec0d18c8290ff167c0cc90271fb6060437583628dbb1efc3de8b3906c21b74868471980c6311a0d5c8250daa06aa356c00f036d18e636a86ad0e3116a604885a918a5171e40c83628b53018c2ff86090c1616a463e86bb0b8e31f46408c5d0f7e1ef43dd85e30bc2176c5bd854b0e6e0f4464181a318f6136c2548b648b8f018c3058c5d012209e42f185db20de182464085ff18fa1aec30885c708022ecc3df87bd0f761ee433d8779190a1dbc31c821914f118e603185ff18fa1824640860b00ce1efc3de87b90e6e1b9c3728c830e561a84569818914ed171e3df87bd0c722ce452286dd0dca18f457245a98b52171a3e3c7b90f761dbc29f809100c609e4351879d8f8e0f822e3c5ff18a116a63058b130d76005430885e300c6176c83785ff0c12182c048827900ce1efc3de87b90f62178431c8b39148a0aec31e8b0507a22ab45c3835d165e147c2c185c7193a1cec39588eb1f822ca42d4843510fd171e15d86110f2e1e743848a8d05e2092c2e3435d98c617842ed84a709b60d740d18819193a1c242f74aad8f7e1ef459c85e10bb61cdc55386dd0dca136c0cc81a31fb60d746324aa78f7e1ef459c86e5165d18e63df87bd0f762cec5238639167d2846099805a91870d2c1a4800915b5223e30a838090fb0e94561486b84020fc4169853f0ecd213600b87bf0f762ab4553470d8c3a3f22152c65f03322a3445d8c950d0617ec3bc8c9c80c7018c15244b5a03a1ea21efc3df07090aae002852682a307041074063909a316403180cb089a0aac048815117f602e4606415180c6032c25a8797002a005c33a803107d6054225ac06301961134155884d034612d42e9833d02ca10c43df87bb17fe30440a4870d193a1b443bc801714221a9456e880188ca01b2386c84d0196068c031844d096a2ffc1558c110292174c19e81650f7e1eec2fd870d192a1aec50842ab85560e4a386c0cb034617ec50d86090cca2134031844d096a10c4033870d1846325435d80150eae06647e49007100a202c118823503fe30dc10288c28e1b018c2268797002a19d41558030896b02445e88bd717aa1e5c00a80170d761de45e785fb17a50e4e2b483f08557178c03183eb094a17cc435800282a317cc25283930005018e42685f307e62c9406581a307de2cc40fc80630c1621f2031c8010ba60cf40b080910f7e0d2c1a48343045e01440448003001e0aac0318c570e1a1e5c5718bd7096a223a031c349067a0aac03181509663032c2f98aa903fd2c960658203026229f2591c40f07dd2c6e42189ac963310fc4a54b1788762b5258ac3f515a90df6273837c96270fec61e4b1189921282587c6bb16392c36007839c961708640c74b098122314a583c5c10d692c0e2f185d3047e1162580c00716011fce3f980ca9603074401d496180ce0d2c1a489608fe70d4c3f94aff990a0fec6334afd86a617da4b0c39b0012258257dc00d07352be61a9802e931701144c547198f2e1c6257bc83d03312bd630185f695e7070c0cd4af183a2063a577c27102fd2bb636786d3192a068c6434aeb9906320436786190bdd2ba6110842695cf032c1a9834b06920d0c19e80d90006002483f48338196068c2ed85d30ade20cc2b84ae5a1a20d72570d03d0335))) (q (ReplayFast.packedGroup 6 0xfa2420c21f10670b641004827844201623fec40b076a0d3a3f9c62f001e080c0da87e983fe0c5416087b08f9b080c3d881fe8f8f0c7c3dfc5b902c91ef62de81648f770fa43f4806c8f730c640b2473d90c21cf23d8c25f05ee0a323cfc4b306c51e760e986290cb11e6e0d8878f862a080a39fc00b0e7d1dee0ba8173000e074401a475782ea05bc39fc23f01051cf630f83828e771a4434983010b2e19b2393c47704ba1b3238dc615074a18fc1c0871990c222da388c62f07351c262f886970df31a44370c47d0d991b7629486c78b6a0d3a35fc56707e11af61fd83e48d570c642d9811d02c11a967e18fcb07061c440ce46a18606050a34fc0b10d33096c0ff46798a5a1d4233bc0c50a3603da324c5b706421c9c3c74633881a0fba023c3050d1a1d6a022c53b05a2042a021c0450086011c4b34045939a01144aa460d8c9243ca2f3c13d01a5178e29d87528bc317fc0c645db878e19622e9c5f50be619522e5c5670945172621083708b8707fc18b82008b53162c2c884a28b4b016c02b8261015d152e262854181b60354164905e802b00545314519802a27c2278c015120111c600a8a0e88d300544ed42db802a0b6a197c015065d083600a820c88bb005484a443d802a429221ac0150e7d0f5600a90aa869f00542f3428d802a0d3a145c28d067e0a2a1d6c6cd0d8e09741c5c21503fd0dae00a81ff036a06e410a82c1069d0da638b86b686bb0fd41a5c43107dd0d263088a8c835718640d543438d6e2014386433d8de643ac46b432d8c3213c2189c40f06210aee2269050854b184458d857e851f15ac0904279813600da124c2e3040108de309884311b6190447a871a841f07140cd41a389e60a6c1074015802a1fca0b3cfc30f5104c6311819a8197187c11b40918daa17ba033c6171f91018e30b901a802f22ec4384015802a005c324896514f9005e00b80150bfe032c4618a7c80630ff44a54017802a178c03185f30ba6032c4b08fe908b100563df87bd161200c435d801502f6314200acb090062019c33c8015002e1a7c35d80cb0b520244031827902620fec0b38c1f18be181c1b58c9315da167c8138181218209ac5738be082cf17f4589413187422c2401880670cf2005400b869f0d760cf406585a90122018c13c87bd0f76306c63e85fd0bf631746408a7714be17bc2cf8819204e0d8c0c084a90dd231ec5ac83870941019e00a801700621a7c58486bb0196024403182790f7e1ef40338c7d0bfa17ec0bd8c5d19020e841b08a7721a1019e00a801700621a7c3528b090d761afc19e80cb0b52018c03387bd0f761ee43d885e30ba604c40d18b2d1536291c59f8459070e020415d872b166a280c38585190b4a059c1898c23192a05a42fd88e111da23fc22e879f04120cb415241a380c602442f185db06d21092098c015002e00c4352833d0196018c3df87bd0f76178c2e9817b03462d645328abf164211640988079007211c44c741a38f7e1ef40bd8015002e00c435280cb0be61eec0d18aa91529068e58480310d7616a45c18015002e1a7c35286bd067a032c1bb809100c609e43d885230346210412488eb051e181c6498aed1f921f1c43a8c9707c21e6c2a085ca851f018c04887bb0bc6176c212860d148e1b6c15d873c834702443dd85e30bb6174c1d683af06b210945968a9b148e116403c801912f900c600a833d01960ddc584806300ce1efc3de87bb0f72178c2e98b7b16aa298422c82bb001a068c383872b070e05ec58e854b0a4631f40b488e904920a3c0188b3a851f119c1fd83ac8347178c03185d30f761efc00a833d16aa11643de8b7b002e032c58485a90122176c0d186070bf6109459d8a490e162db438c8fc107f6152c62f41a3801a1efc3dd80311676068c3dd87bd0f7e2dec00b806301221834524817b0e160e1c5b641a3801a2022018c0630122178c2ed88090849005619e80cb161216a4031809100ce1efc3de85e30bb60d0c2128719051e18340bd83c1006200540d1834b16722914594838707162ccc3858c23174607041a48c3686970244031827907f6292463186190f2e1b3c1ea8afe8347019c3df87bd0f7217842ed872b03460e1c26d8b5316522d141fd86e518c500c61d085e300c6176c048842500ce1ef43dc85e10cea00c439581a3070e136c5958b270dca3152018c6770cea178c03185db01221094018869f04f210d41a58c9f18ce1a6443f8c2486971eec3dc876f0a7e0f8443a8fc906ba3152147cb090bf60a3c35d8c50851f17ec03187bb0f720a3c3b788330f721eec3b7853f0e32178c03185db01220d0c212833d161209e450d8b1306950f563dc87bb0ff90d2e00a87bf0f7a2ce452283e110e221d47ed8fc90e1232541a58c64851f00542fd87190bc6018c2ed80910686109419e80cb161216a413c87bf0f7a0a3c50d8adf07aa10d6048806304f21e5c3ab875914921e72147c0150bf6178c03185db012210943df85d3034615bc1478c5f192e0fec3ac8b36851f176c03185d3034615bc03387b90f7a1cac00a85e30122109413c87bf0c220a3c3ac83d598ce2bfc6128b39148a17241a5c63d06c10a3e3df8b51070e0a3a1a1c7190c0e31542d48b0901960cf42fe860706860d2c03187bf0bc6174c3bc83d5184a29f4004800f001a2af422c8a4c87ab1844048806304f2) (q (ReplayFast.packedGroup 6 0x2ec6c74beb8b1216441f84be787f60f82410c1c310412f9607e803a9043188414d819d10420e525f1c55b0a1d2f3e5e783f097c30e945c74bdd97a6128a5edc2310e512f5e1d3910e97ab081454a4bd38b5a143a5e8c5670d7e2f3e2d49050979b16241a744e380120f041ce44e189c6175c2704bcb8a0612824fdc17f0ce71ba43204671894e128427389348cdf198c4fd433d8cf60cf41b2885710a6409c424867103010cf6339866f067919ee3c1859f0f8a212481386f30cf60602502c66314092f262468362978f198c5e2c3fb0f892f0630a83a5155d2efe1188202977b02f46b84bbb9b3219846c94bb98176358a419c21d10652ede209834e976b35ac05c8d7a976735dc05c8d6897632a4c26d4bafa0be41842978398929b02ec6b042378d9e08da405c65f101518e63328638926b18544a647bb8cce1eea1a4c65f06910a9632f82a482d7198c49a409382d6024a195c1d106552ab61a88aac94c70c5c5314aa986a22aa23fec3b30ff9296e3698a5a91e31b3c4784aa38c262a8a4d6c61113592e6e2398b9a972f187c5cb4b53881a2d4a33bc2b70ced1e6e11e879a8d3f02c434f46bd8cc61af23f9c7f311d9176e2fe85da95e7185c57943958c260e5251bc61f146d257630d895c92bf186c4af4b7f8c4a2dfa5bec62516f92dc60058b7083e7181c26c909883e307cc1a281f096af0f1c5ab46dd84361b723cec5ff0f391a2e30e868a971f188c1c143f386ae0fca084c1730211259e3028b8e8b7718bc4b345118b76144259ac62716692c9e1938b26961b18bc58645e385a2178a2e4c6030b91011e2cb8046974f182c1b8435f8b360d7a5d2c3550bed1a96352864097470eac1b14ba1859a041a5cfc3050b261d6a5cec35321e12e6e2ec85df08ea0dc41b7860709bd2e66221823504a51c7619c8345054515e636a871c8aef15e42e68576972f13cc1c14b95900a207a5c9c58d0cd92e4616480cf05112e3e116818e971b16c43c8489da0e61e4a3fcc89d0ff12e2e10d81fc9713066441e86f2846f1cdc11b4b878a06129238ec6190f2e1c725c1c41507e12e0626384a296ff17ec3a0865296fb17ec3a086548d6717043594b7b8a863ff2401c66110052de63c987728e431c843d54b778c4606725bac257045d22ae2c588aa8d43163c3504b0396da2c0a5b9c5ad0a1125361d2894c82170b24067853502152dc611f81b48163098405844d38a6a136a266c4cd09a60d3a5b7c40d07e11eee21f82350f752db61ce8475073d19c633886f296d70fc4239905096d31e1c3b94b678b1610aa5b2c84310212d8e30584c906e91d761dc875c96c3129c06d4b5f8ad212925aec24104760a325adc6fb05961c0a5acc40f07d91b763028a648b5311cc2d484a50dba128a5abc4bb0f812d5632f819885730d4415c4b538c6616bc1f84b518c4a23f25a7c7870ee61dc419283d6969b0b7c5648774901718447e4880510152d2e31383b70bfa195a5a4c20b02f92d1e332901a968b05d40b7800d089a0212570c1c115c225b25a1d03d02f921961d381c110c92a2e3a086fc90071de436882e995161a0a0a9c12d02a60ba44014b418bf61d0432c4b3f9fb6401c1b180c902fd2cf616382bf036d2cee1d5873706c62c943204b39874e068a59bc11f0b1e051a59ac3c100120e6a599c0350076120c2194b31807600d42958483069d2cbe3088443202529ee3338a7a8a230d4c1aa847708a5143628885cf0a192cae1a883530bae17641e843f986a20d4c2e885cf07a10fde1fb83f910552c9e2df8164845714c4294839c8453163c2b94225845608941464223844608a41464b25903222da590c6290cad2c7631685f69637120c0574b1387e211e4584c5af08b52c1623e8aa0918f06dc18e82bf002920063058190885b2004463432b800e0cac16482c3085a0642580c21904010cae01a832b16012c0e1ed839c95cb2b9457fc43f08863d0257dc3270b7e058a576c58d0eb52bae0fc897c95cf08041018217042208f41464ae59b1610e46c64ae383a617fc165819092fb17fc4be4adb84322b6a56fc21b0c0a1a4a56ec5ff02992b6e0ff82010b86298a569c62507592afe2cb8abe959f086410d842e95930c9418d82028f1f0c743c74ac38c16299255fc0470eb62af617d8200954f2a9c1f74aad8b5a0d3c295852905712aa610685b5057214a41a74aa78c16224c1f883710a6216bc2c48475069d2a7e1f7905107360e7c43fc5ad10fd2a7635d868095370ff41b04a998436181434b4a6384322c2c5228a6303252a5611881fe94cb08040ff818f0326295417a8a6494c70bd45314a8d87fa23ec1b24a8985c6049253cc2e30ee529de10081ff14cb0c5c531c259051929862cc814694bf16540a34a5583260b1c0c74a4d83c60642524c3ab06c1291610c8b0b058e064a388c00f0e21286e047801c941f0fbc34884070d99280e24086cc931f07444c749f1920200724edcf45074e3cda4e6c591069d179e14085e6931f063c17e819092fb074c0c74967801e0e7a4b2c217040110b62f881b6885310b42ec842892c31cb4399852d0ea525562dd879092031f7442b48ff874e0d8247ac00703b206c2476c62f153903d607a801e91d7159c25248e184060bdc0ff42638472098c0ff48d783ba2b3a461c48504d202b439486ca90ff14ac197484d887e) (ReplayFast.packedGroup 6 0x3f2c7e18381218a04c20edc757047e09545b881ff05be076c3d84e2d874a35dc43088191c59437e102804a8ef7263c3bd81d115e2084486f4ef98cce3be2871c4a70e054386294873084870a8412181b8a1b711f486d50df8f360a3286ec65921b7099c36550d98cce36ba463c629118d435e3a086fa8ecf19843b34c0b98162e0a867c6190c3a3c6a6b5d0371ad543362a38f90a197199477947658f2e1d92864c21f05ae0802863c265015d1e362db878c87af0ce41eb50c583762a1a850c6190cca4282861c6b90d6941e63c3907916d142fe3c38702a1774274833828ca17306ec0ce50b78c3239e2796c6651e5942d63338fa98cca3ea2859c0e9003d3b0e33386651d8542c6166905e9bbb09ac6ee8700a01718ac8054d2387fa348a856c6671ce142ae76c86d71d8d30de61b817c968708141188b42a14f16dc3c850a58d5207ea851c741212e1bf42c984dc85c3198c170500fa01e1caa61cc26b187142863c1909f908a15e284ec21711a92b063bd8ac09dc3184477050978e821c0284ac23121230b4c101508d9ae23ac414d87a8a117086408b5089875607145d1890101e9421e10c819290d321a441d50858e821caa841c741032642063808b9f973e1bf23c4c7010dfa1e2426e507f87761b2a59ec28d16ba0b740fd4ac1931e2b040e88af1036e064412b831d167a0a3251ac6d51ed5231e51a81d30322231c0c7507d9b321b446ca505da0ba394a805c7310e56402c1cf50798ede1eae18d87aaa0e3165c2174adb95b6086462a506d847e1fca33cc7030df60b2c33c4ec997d6127a763cec70daa3b22835cf610d9e3d7a82ec6d51ca941666cb86d51b31414e78686d51e15413e758904b8daa3aca7f0c6631fc1410613888f0a07f1b5c7ab4fb78f221cca633c2f5051110b60a4843f08592e563328fb688470a6c6f643b182d20ec41d7441b8836108a513c65f0c3a2e5235eca270d7911463088c6688931144224834ea077199c21f86111fe140e633386110bdd40b62b683f09ad7070c6b541ab8cca06aa592cb25193140a66c386171b4d40963088ebaa0431b647a6501f8c22187474e50158c2218747824d9f8d76367a76fc61d1dbd10b611a842ca02710fc201442d8cbe10b484d50119c0217ec6fe4c5ba0a2316c1f843bf89fa0efc1ce4b45889a2d1454f4711a0a21c441f7500f8e62402e19089548e230fac388887f0b7540267a985f91ea1401616287529fff10ec3bf8806972b1aec5ca4ffb8b9e0592131c2630d91216e42d84b69f6b18547da47e58fca205a7fcce870c0a3ab231ec4b30c793fd67fa86010bf23d9a7facf650bf63db27f9c5bd02c11536218854c9917322c30486071dc5322e3698c8b0c163cea7f3ceed0c163ce27f1cf370c163baa5a1c1c316862bca7eec2711ed93f6610590c09f6b3ed40cc413f827e0be47e7c30304013f3630486050ada092417183f1042e320270cc4ab095238627e3c40108dd3f1682c83809ce718547394fc183ea062a7dacfdb08dd0cf62598271067919ee25982710da219ea762c56d20a12b1e1d38ac698731ddc61c434b87ea0d2c1c04e73874a218c42b8e2d87020d742374ddd8e6a19026bbc1c3102e208c6b5c17d17aa2bca6b4c56108b5358604d80349963026c02a4ca183c609ec0c54c9f8da63d9a52dc77914b532763698dea99370a7c0dc4c99838626b264bc65f1ec91fa62f8823f0b562dc43f48254958f2b1c47f4c9583862bba649c23f0e5127ee0e389fa99231b5c79e4c8f874e0e0261bcc370d01323636c8d989913133c6444c8b8da63bba644c3c906dd321e3698d9491ef185447b4c8589663ed25d0cba1007131e663c803499070e9c44b4b958d6a2e545794c818f5e1dca63fc4ed070931f6191816098f713b41c14c79820a041c29c803898ef14a426e4c758b9a175c2844c6f80aa01642cc814298db084c1004c6b87ea1f12211c423069d31a62d78aa498cf199c2cf4c65838607046584c6382660352630cbb7069e11141f74c5f8be600ba616cc2d050d31762ec85910b49316e2258bb691bf015446f805a85ff0a1c17f80d492d7199c4b54c0b882a302c5684c59859214bc82f4c57a1a22e8a62ac17102ea0152616c2ff05fa30b462a4c538946314c2524c5586820bfc17e80af00a9314e29484e498a30fbc2d78572989f176422d4c4785fa0bd41004c4388fe10923b3c7790ecd30f61fd861b1ffd30e60c08683186f211c4094c35a00e199c0cc4c33814e01621c8c13d043a01520ebc339068a075c1c84c31884a1692617c3250e5930b602d847f00a930ae18a828c976f10245db48ed862a23b2613c5f1184d23b618b88ec98530be40a148c1a04e08c4460817e984b1dac6124c2789f208ac2504c2585f619b2495c663074e24aa611c65f07f626ca610c5491ff91b1e8288b6b0d8d307e2ec85df09c9306e00385268cf7198433d4c198646059260bc65f0bdd30560b9817101a5304e12d80ae980b30146ca4c119ac6303e05c8d70981b0c943c84c0b8b5e209c23c845a98130fcc2b4839308e612942da845a980f08141698200980b09c46ab463da00e3f6c41e817f06c618f43784bff816e355a5fec5f10e621cb429785b70a112fee39485c3048a096c02c47ed89ce1fb25fcc3a706c52fbe5f78bb91ad12fce12b824497e3136c29a80d297df)))) (q (q (ReplayFast.packedGroup 6 0x1845564a6580c22992531c06114c528560308aa89403018456147fd80c21ff24ffc061153d1fce03087f293ef0184553436b80c20daa00ac06100291466030851889e30184278447180c211c2234c06108d10b6e03082da865f0184197420d80c2083222ec06108b910d60308434869f01841a7428d80c20a324f6c4a7142927a603085f1073e16bc5b684a1184e2f324d3c0611356269c4a949ab880a0fba4d3d12120a1269620686030c66424c1b840b180a202c237ad13d100217fc5d390990d0e195c0bd86250a661bd4165874e933713ac47746998bda2a32219c0610c56162426e850316da44541cf40ad815a10cc34c49978cc6252a3f2c7e50091256e1a886071639254e313904681bf0914101406181be2f7c030916517b11d9e33085ee8bcb180c84c45dd812e31fa2eac4390ed10fae3688766868f140c2dd433b90f229ea030c061180631545ef40618bba1794030842707d630ea0bac7ad007905ce30090e682e31894399416f8bf2196206fc0b317d90186601806117be3154622406180c205d40b88057175501866018be918760d1c0ba816f02e20cec0b983fd13ee26ac15380df132e266c4a98041134a07e45e18061134d037e5f680df02ea05bc1fe89f70e7e0f745f48bed0baa05c42f2895b138601044f481f913da2f0c4ff845501c62ba42818a00978705d40b7873f178526ae61d83fd135527de1a3833b054626ae5f6816f02e645c44fb80df135545c65f6816f02e603ac070899a9fbf129c7ef43eb82ea05c41f54c5582de05c48b843eb80ae0fac62a51718ad2048284dc65f213545be3158ab8a27f086c89f48858cc622128b6c235035545ae8038aeea2d307040bf50338ffe188c819516790be21141ca49ff80c201944ff516582e205cc26480d4a2c71034185515b8c5223f28acc7db0039415603590550335312e0e0819a982b071415247e18fc20122600c3b70f812fd60e9862903652fa60b78171023d2f7e62580bb17d908de11b857e95d317540b781710bba048408f82e30add0fae1ac85e50bba2b3c10283f502de05c41f5812115d11f2686084b30f912ba65fa8ae922b63002574c17102e630521f5cae9040a0fd40b8817307d62fa45ef8c15982a035413584a721a92f7e8ac8bde983b110c1c24be986b217942ee8acf15d20fac5f48c1d0172300260ec3f3017630728b0c35522bf000c8aec195002112e647f884f0c36110c25c515b81722fa2574c3590bca17745748424912b0e9c3118894a2b30fcc5fa4c0397da02e4601515786aa3f4a5facbd9016a300a5efcbd917be02dc5fa4bdf817602cc5ef51558cce3f7a8a9c4cf09aa0d3a876c5ff21d94546167914f84be07d2358c7970d6145362c884dea29717f432c48dd8a6623728a4c4430d6d451e3238aed09861d6a8a2c52f0a6a12827e7c5351f9d450e0c281870e052e162ff8b84a28314a42c9834ea19b0cdc19a82849f330c043364f87856209da75bcf991d6e43347c34f99a2823e642a48eb8a28315142a18ec0a27f18140c7483f800e0a8a40dc5f10d1d1a2640d81910d121e4a16ac83f05a944f6305818e809b0c0c026913b0bb2051289dc04d0865166e2cd8792a2730a8c153862d036944de3c8872a8dd308440ef818e8d3b18bc56042b58386185c1d28acb0e360e0444b885910c63f2c2c09007106240dc0bf8641033a066c17582b50a3e1ba406182771076221c25b869d092615fa0d1c1c50752068a615c2bf185503ce3ed8819003e0d8c07984a701b144d606980d90b2a05125aac61916a944ce31385f6a25f16242d8834ea07b40f40984fcf819e041a363cbeb0d8d3c4e89785769e1f21cc2e088249bb33f3c08f4a5194a23c3c78984ad1bb129468998a511bb544ce25984ab1e4944c63f78572a25f15cc2c583eea25b0984026822e9fe7020c7f980868363002c0d841618b7e0582895c59b028944a6108823903fd2cfe3eb81c1167e007a893c4a10c0e445a892c31d04ba0a32891c1d3215101ce02b847900e61692363c5290d8d44862c485290b5a0d3a88bd1172131447e46e8700a23b0ff41f350bd96d642f4828511b857e0b1437e487f90fe102c1069050a23318541c1511786ea21fc25151158b5e0d3a889c5b508b1273684c83710a522732888c40f06e1443e2738732a20f095c62d4bd5838225b45ea819aa20b16f422d51038506206a56cc61715b116665b58599085d440609988de82a30e9c0a84b3b8c262cea31cc6190c711dee003877a83af18a40eb4acb8c2a2b2a872c60121c93b0e1ee8ec29583001c560432b868a0caa551c6cf154543ae2ff90ea951717ec54550d78bf6435a87fc3570bed0efe31583be84f3001413c44e38c4e138a55bc09b156d43f613382c703d943ee82f80d8a1f30d547f44c5b824e0c8c12248919122158c62d50f78266047a630c2c9050d224662d855718c1115e4488456a0db002c00185f511cf16ac5b8825504860c544734757801e1d5c83650f58f0e1dba64dc3ab038e286a121c62d001608fc3ab8c9b04852b660e18ad8a1e7086c08b50f18902293a3f4c00b0eae1fa2463c5ff118d076e31481daa1df417c2eb8144a1db079c0c850eb8002231a121cb71047e090c3e650c586aa08ca5a2c00d1689430e86190c4a1cf1e1c34b509ba13620a41c050e58f0e088434b50c58c46) (q (ReplayFast.packedGroup 6 0x1ee2902c2f9028d480e2af9178a40311541f751758cd245d28efc0090eba477c1cd407988f201e28ffc59509b547f638c888e99af199c66b47678da21d9a8fdc5e317f947e62a48838a0df41bc0c751f78b5a15d28fac315063e047a8f9c281051947c631681cf053e06ca58bc663162d426e30a8443213547be1d28a368287086456d81ff0be6000c124883318de01c412d88df015e17640a14fbb83c2063a7dccfbf1f761b547dc4fbf8db21b5c7df482990520e126dbc0bb016e36da59ec0bd016a02e46df45c58cce1714426c66710991f7e31585030f031294250839f873e2db42d7858904560d3a3bec6190daa287a33bc7810fbe12da096c2f51679031606282ed0cee1df409644738b5e11cc1a751ed84222b2414651eb8a6e1d3a83fc6270cb241fc32a47cd84b20d1419c87cca3d316d44e6410f8bfa138c4c6810f166a14a42c885b518760d3a4b4c3b70c4e17f42818399180225a425251e78e82425c2c986fca0eb17fc5989074a2670d4c89950e18a664382842c6252109479626683670ac20fc28c8c6cf2321478e1d291e188760e024a7c94f12e20edc8efc5b51479477625184a10a9e13ec1a751db8ad2103c202840b099212ec1a791d916bf16e45af51d9824e048417c8a60a3af100447f407980f2304a8eac43f0cce0ff41f251d3857e080c100878f002930863348c20a3a342740c8819304be0a32032c0650335473e400803b1f9e0ae28e6c62f0d59472e16681f4a34b0ea48d251c9a0ce44be84e912ea38f10e4565478587521e144624b4384922d0c55551c5826a418a8e1c3fd114d28f61b8909908e62f62479c8f3074a28f2479c8f31d75470620087c4a37f00ec01a848307a10bfe17f80d8a1d343a40bf51bd87fa27f633389fca3771294250853f094e3f8247dc8ff087623ea691c3fb1a4546e609087b9024946de1c185eea36b10ec3604b658756071c0bf8b650c8146ce30b8f9aa363185c502438390c220641c191af89ce29ac1b14fdf894214fc7ef51ad88762b2a8cec20103fe0b7416b919ca3570d041a28286a353198c1fd8fb4962f0fec58b51a788720fec56551a5887240e4430888e972b197c5ca51a387ea40b21aec86110320e041ae8360951315b454451a1874a46821a5c57f1f6a3f2c1a551a1875633e2363c5690d8e12921caca6f0729467e04f8056a33b08e4146519b8aa6279a8cccfcb12bd465e57b86f0a32b13245e549e993d212928c5c4c913dd11be1d2918b08dd464e26589ee8283050406a51918c3e17ba8c7c86122311b1e2b486c6a31b0e947e3918ba21244628c4c52f01a9461e13080a880cb019400e4455826601ca198c5af06620dbc23a84550942153c10646c78d8e128a58dc3ff10050c9e12d8b1a82c30c9c0b0518584ce460e160828c804b120c01280aea24f14ac1c3912685e70b340f6412f8b0e0bcc09751818bbe14b4586845a957b0b9418b81fe8c8f191c1828abca2ff02d46eb517d8a560d3a8bdc2fb05192fc61ab835117e2036a515c6d91d65280e1ab83550b6215ba4f2c5ed0bd623ba1efc5eb07bd27863698cea93430b3c146494596ea2aaa491c2f70dcf0b7c14646e58dca247437389448dcb1bac3728922933f0b9418b87289333132c25045a784ce169a327c3c70f81169e3278a028a770b4429d905e81e300a483040e78b2211ec1a740b188fe02c2072c5a701ca2684078899e81cb03940738a2a8b4f27944cc80e913c1054e2d380f102a545e628084a483e31d4c0f881f504be045a8bbc2f5062e0a325bdc6d916f545d636c85431fe130de333820b07fe1aec61b51738cce3a62459c0bd1d4d1a0635d865f135a1a0442388b2a2e302f47574c5998b203528b2c6bb0e35454e319860316de11748b15141842229dc0c5513d89760d3a53cc56d14f144be894828d05ba2aa2893c47507b1449630f86d7012e28da5e1c4c71785448605a8dd4a22f0d0419a824503f541563118443046a415288ac475069d43ae1a286cca1cf32d405b8ce4a17b337c1d28ce099bb070c66d83a519b942ee4ed8cdf19c20e9467349db93b642ae1d483ab1e61424e0e18ce6a08f38e472084eb1c7540d65ec909890ab21540c04fdd89523d8a70cc0b71ebd384e6fa8e191c25216e7ee8de88d97255c781426984d21b2a2cecf3907fa3d4a245c59d0916145442d882a9e1f0d041a282889d8f0b240824dd98992018263fc62f0b762db42d7834e92d316bc2c484bb08920d3c22e896898d30b5c6ec4c558cca311630e84b48d67199421f8f0f07d1076635d86b30afd07560ea81d9051930ee2398c2b87860dc2613c4a118d2129260bc35720e513c62fe8371083213c2601d0ab0db23b1a5f6c33f058e44d2030c061094104c6311903502612fa630d8c1697bf0bd4146437d86fa1282030c061222d273603089cc97b301848a94bd180c245025e7c06122491b1e03086c6979b018485e4bc380c2449a5dbc061179d2eae030912e96bb01848904b3d80c230aa43fc06110fd22460308890966301848754ae980c242ea20dc0610835231e03088c695cf018459e471180c21c42224c06108912b0e0308bd0955b01845db44cd80c21332111c06104452aa60308ae6844b018411246dd80c21b72553c06116612a7e0308b5c8b5301842d447cd80c21f3253bc06114ed1ec603087b0951b) (ReplayFast.packedGroup 6 0x193636d864c93e30e9c4f841298ad604a23bfc6670efd3e1e3318fee81ef148407b4f1b8a6e4602770c21723d9171621f85c48f0b18543c24e99868a45020f8c2cf03e12dee3348b7a9c5342ac85e46898d12062a3b2c6650ec933f61dc91de97cf198c5f34c7f801e31fa67ac61d1dc1093e127847298771b4c7df4c258bf6479a4a7c5fd129d3076301901883b7002c0ed4bdf8bf6425a242c2fb090911ce2c5847281cf14c40734bcf8b1a309246bc62911ad0efe00483be967b1b548504ae9a2522ba2518c7410bf61bec180909693371cc42db872c847308e41c5494d8012288a2d3c5a7174d25263138c3a927f48b45ae493d8c363072499c7330e5a31d491685b90a5a0d3a241c4830155083e30b820e9263082c4b6491b84b6170c12249178172393a48ac0b91c6d244e86e8652915702e46b148358a5246223d5c59d1a751e963c9848a8e4313f41a7471f884e0d3a326d22f095a12cc79a41cb9e92072c77243098cba05f2173ccfd0d7633ea16ac2e706123e1c16a88348c873d2c2768f6089df411c2778f1b09da3c9a277c4ef09e63c5a28bc4ef0a2d15f623484a48a2315941a7448b864a0c5c3b841638b660c6408e816288a716dc3d544278ee616c43b843d78ac2414217ec2fd017236dc75442fd967a389a0b9c57d0915058685f81610c021e1c37d82cb02e50bc62968b7282e70bf410a828d05be1dc40b9820285b70d441a9847b07a505ce192801482c30bc43c381610ee21aac87a416185e2190c00086010f0e1a4437d90bf059614440b08b2702e60b6c12e8a3082e71e1c0b988ab07ae1dca178c6010f0e1bec3488643000242fc16582f1084e1dcc3b885b106421c82213c2f5062a2f3c8c2913885e342fc30087870df60b2c0b986910c86109c32682f0884f0d4c1aa847d0f0e1c7c21387710f4a16bc22947a58002022c042825b22ed109e23e835506a2162c2138357000214442d8876d010a15c4027811e8e3f000487a8b690a220bd418d808b010a096c146464d86ae0d4c286852d16e61c7c87a42f182e618043c3869108fa1bec178891321ae1d3483c858b069d147629b83d085e3190c2fa81730c021e1c348847d0df642fc165851d0d8a1e942b282f08a3b173c28e87330ea10bc6321800106a60d542fa817307ea18043c386910df642fc16586db0eaa435c326864b0d8a065c0c781b70f4a16c43b882f522ee0a1405f82f1122a2ef42d8877122ee0d541a9819715ca08d448d47a5a1ea2da43d28bde8c8718043c386910df6244c3219072922b253405e8e991d2e3a848b9899a922705cc30087870d2211f41d64677816a38a22c1c0bb1c4e02d46dc451d8b9e43aa28bc4f31e850f5e30081730f0e1a4423e86fb0b620d3c3a6874307ae1b32178c0010116145c49889171292250417885830a3a19da28bc9130a2e2b9449f893d19ea2452489c92f1266244c28a8cf585e2160c33b4cdb99aa33d40e18cdaa4a316bc2aa8445069d0bbe22182eea49f18ac28183988e7b1cf4048524da43a492e2af834e953b197c54e4a8d8796263487681e7019e00f250ac9f7080a102c5468a1520a149262d6850f0bae15d2923c3a7171d0a7e150829f0519316662c84a0a48b159c1f647658daa1d92921c40d0c06458c2988374a483180c206863316a648ea70dc65f0cca386a764c62b0a0623ac807923f0a9e3b2291fc44b088a0d3c29991dca47b0ffc1a4523b86ea0dc423a8bd89f9f0c444c683cb170a43b40f38051007a298e1648fce86970e9430a834a84470a3411181df83be062a4f5c605115a298c394437b90aa06041bd8817110227aa91cc6130752285c04849f193e223fa91bc5330c9d3f563108fd495bf0e944d645a7a27e169c56f4105859a041291ac00f0c5e06d2919c1e707961bd2918c13300a939d62b483ed0896111425184a5237214a42ca834e9cbb189c1db85fd0ca614cc6004829905220925ccc4f305362e6251ec44b088a2f6451e87fd06e930ee1db8c3a9cb71d8435b4dbf9a6e31f605d8d1a96c3344c0598d1a919b1afc2b383f520a210c456547bf810a31f4043412986ae0b8c5558003024e01ec3df404ba0063f6c025836502522d823fcc20b11991efe19187be856f0adc6e18e5d095639d215bc2b71b7e12cc72d42b7895a12a46dd40f781920adc25b87f901ed093e2e785d7049d43ae3d090eb0ea133760e38cdca177393405c8eaa9def0d441a990ba9dbb36e41388e5099ab335477b81c51db92e5e5cb8861012148be6f28deb0952377a242c76b15d909a62428268a45b17442ef85089fcb3f941f15199a33221ca90cd219094948ae202834ea3cb0e943cf499b8c3e266a888cb232222408c23a91e4a17f180485f52298c2e070c874486d8eee21b2913c55b176d024630f8090935711144d5522596a613342238632a2a30a0c08b910322a21c02911c7310e5a0c6c85352218bfa376290fc13301a5487625284a3243713fc57bc4c1069d23c63678af711e14866273895e8d43015c3508058a42f0ae423d842aa21b17ac886510b874a442c5f0486d90da1c0a90ac5f10e011f4e5f4861b08861f4a909c29b0ebd48461d291188eff10e43bf895ea41f0e948d78be0a41b111c1f751e98c3a20ba61dc5fd073a0e6c61d85fd23d1482e2de80811831482623e89cc93e7181c4f952078b72))) (q (ReplayFast.packedGroup 6 0x28320b1c20102c6414294bc49d18ed1f1e3e38b270e55429e39690a70e614a560598e50a2fb16b48be46438c86394a949ce5301763d82948c0b71bd94a3e21c8030a16314e401990b0a51b3d74945c0bb1c9d108e2118db8a5130ff469d444989f21122943ceb10172394a942cea7250702e47244a7f94fe3c0a93ecea9243b02ec71351dd8a8615247545163816a37ba895ceb3200b02e472a4c1d8752083c817888e8e4f1cac8028732860f0c1c89546958d2e1c9c34a4baf86820912457d1dd0ab6128a240c48122c51c9e2fc8726841b2c44264820d06dd0e363018c1d16de0e34349468f888e22ba1dac6930d1e0e361828b92870f1324588836f07720ed426484ff06de0ecc1c3838d243a0d3c2c78baea41f0ed49074e758ad239d41f649bf8a9e26fa926c3ef08ba0fc290dc4c11cc20d3c90884a48afb130490d857d249a309c1cc43b589760ed41b7520f935649f4730844b241d4a063058b0aa4ff3d643bc8f52a27b164489e4c13a42a49fc37d4abb88fe304a3adc6bb15750c0625d8e60808f011c3ad830111c549fe180875aa47f18ac91f900ea46f48dc9224c6791c629546334af78a522bda6a4c6bb1a913dfe27c84ff245649f427c844524363dfa93ec9ab1cc20fb293dc3b3174d49e61a78beb23b949de10280489ceb113473a47b18f6229da93ac6070cf216345c0441f869e233c20f85fd07b1107e260841e919f130446752738d761ac255dc20f15762f82938c77308a61dba84cc3b321312746506845313a11c862828720a48b189c1db85fd12250f161e2834ea22b48ac2609245222a0dc24f9c3b713e549be5ba8202a223181c888526d8c4e2642915c40b245549461f7925107e149ae3cb8f3ea4cf189c60b52438a06114a908c5ad0b6a0fb2907c9bf069d466620b83c5061546261fa8b7aa2f7086c4715167898e05828a6c4a700c1435e8cc8a7aa16b21ec8bd4fdf8a063f7c5c34a178c362fa42218a16a1472c9c499422b8c5e128411584a4a0ab18b45c3850304561282788c55720a1336e677866119d1335609e8abc9873336c66a8c39038e3c425d7c0db175e0352031c1c500c53fae05c8e4a9eff128c730c55b2145384e2088407069d321605a8eb4895b384c6428f7d095a3dfa642c4ab190936fe05b8de89a3b02f463ece4b01723aa261cc1c119a92f860e286170c7d2f2e67280bb19812ebe1648bae975b3cd405e8ea2839b07340e7828c89bf10349218b6f06ea1fbc91284de9753023c82a4b6597be30e486b468387f61a0a17dc2fb0e052a8e74184a91ced1e2e73284a91cc11bf63c586fc934342648a68370928b097c4d048d98606014c4a2850681af0b1c16680d6868718743338342916b197c85a47998d9e3ee2258c3fb1fd62f9a00ac23b048200548bb8200895f00248ef40a1851a2a7c05041df8422077a050c00501423fca235c1c30ebd0cce80e87fe83b31b543cb81d8853334746918d20849b34ec12685f30be22b14695422b801e08aa137c29b09e6459c5f0426d9032483a126cd3b0c0234f490891891a7609341368ca30012477c6df426d8c0634c41368ba31b7e215c8ef800f185234b2136c4a709522f2c69b424d9a76180c3009189175a2ea469e8d311a7e184c39b8c7d1a6e346c9358ca30756071c59d8b6524ce0e5432088d904de09b425384b1095e0a6445b88b9094612843ed8819204e22d4273801d149223146a08aa308d609343cc8332a4d72be49084b3b9062401c30983ab038e27ec59d43958c261cdc1ca8640a4d31b54334859ea4cf071c59d5263888a498a930c55b0a9e44f4250525b85362cf232ec30f0cba23da908cdbf24c2496c93391891a7a34cc68d83a506c6213c7e5921109ce129445a8d410da219945e048b58ad622d2071c0e3003d499e25392670942139c92d91891a7a34cc6a086d10cca24d2933c9ef24cb346c45ac0b91a4d0e5645b88b5103221141ca8362a4c7101c1f752619a62180c69d525f8be6017292ec29b21d1496e3008d3a914b198c7e883fb1149496625292578c4a2e3292ac43b0699494e273853f1ffd47b62f98fd2a3cf15b409351df8a0627a23b1c3a70ec5462669d85f91a71461640b882317a946063118c8ea2f7215c3375173862e45ea857c353215d041616690630209288610e911680a301445105141860a1a345ba51398a561422058c0b10111115622a800294370eac50d511f89b20362875c439019543765b583f108220d3a457c44f069d151e1da84f9073914be0db81b9037608c445742798a5e09e20ecc65f03b115162a28f630a923d3a2a2c5450a8e3d6286dc6d30db23dd2457c80b115e0a9220fc41f06dd423e84781688b370c1c2cd4d6b846a202a614d0271ad502be61485d9015d3b1e56487908217182c0858ec704f6418484c46538cb2436c32941a1a0a206843558254a17f071434550bd868a0cfc11790ab957a080262ccc5901b5428e2a7834e971b1d04842873106422e32850c76701e707141d580f2a02708d480946a58752071430f88430d49425e2988baa98ff080c4198a9e845716241158c7e8d5b074c35649598cbe10044ac8894a0f31d042fd862516fa196424083d28f8313243e05047973625e280cc3a50dee29bc88c430f838e05fa0ecc61103b1054e1878152913b163444e4fef89a2447a7dfc5fb2145) (q (ReplayFast.packedGroup 6 0x23ec74786711d563ad447f91a71d5923fe1ab8ab91d5d19c6338921306ee0d5c6b7857f192623fc7e58b2f1af519c61bb89fb0bd219c2504c89714120e02338ceab0ce22f02747cba31d4923ee0ed88fb0891308e30d8c2291f74aec82a8ea7182e484c47d8ea49af708cc6bd48fb9d5a149c1fd80070016332c47d8d708fdb10ec30d87ed05dd076e2248ea325760d5c7538e8703b63aec82a8b1d0fd23a3c1ab90550bd62ae47528eab074a3abc1c1830f00ba332a75dc1db1d4e4aec82a8ebb1d4a3ab48d48eaa9d7741546b789fb8cce17bc43089fa9adf186c81241db9d4e4aec1ab907320aa35bc0ed8e8f9d5a3a941fd91bb1ae2139c4f24d6f9d4e4aec82a835720e64aac919861b1d4911262248ea899273aec47f8eca93f73aac75283a51f6a47841fe8d711926349a224c9fb1d610c3e0e38817116e112418745518aa2279a4fdd04725763a9c4fd90ff0fd241a47518ead1d5635c48388ea493f7411c95d8ea71d46199c1ab8ab9213e17dc3f49069258e17bc4308d6f13f6000a6b7ce8f1d16478c6b7506986ae41a24fdc00713f54b1e30f902493f723cc2bf859f0bde0e0c5578843204e3aec75f89fb19994b16273822aa08f3aa475892c51d46305c8238ea6a58b3aa4961c5fb21fd4b0630d843922e94afe30d86c188721b0290cc86124314aee0638e94a5671324959904c911f223c44b8a0990ba129c43a8a08a56f10e41c0501f97aa332a063d21d018d15d635d8eac899b133437d40c7a56e407c0638ea8873f132482684a118b214042ba426f89ce2c42063c26f018e3a9c1cf8af51d4a4aac667801306a2132482684a10a7e139c7ff8fce873f031c13792b715ea3a9c7438eab1d4a070c66592bb1d5909be75492b7018e09bc1cf8aa58dbe140c5c384a109764af45524bf38a06151c5b68469170d0e7e063826f256e1b7c2818b87094212ec1cf8727001a1e8c3b6820317e6080295ec5b10e4d4aee1d491fd887247f44d652b986a2053a95bc8fd018d4abe6ec8ccf9b96309e0598e2691ff0fec1ab85ef2352206443c88ff147e309c66752759d5e3ad63688eb29af30e9c59f4bc583862f12613cfd31af12f161d28439111e0ad41844b8d8a062e345c34ba38a0612942508c27154a0e7c9278a930ba200241ed436389260d8a063d21d018d2d963698eae88af115c55b44af8f2a1fd21e4c66309521b4c5e240c79d523a8c1e48e87095e3a9c80f8eab03863a941d2843907060ad406344af84de0f2474390ff1d46140c25084a7170e14fc8ef800d095e3a9c7558d77103221e45d1884d19510f267548c171d0e0f247568ea31d4e3a9431183fb0cc60d5c85a9027206e46ec27388ef1ae22f5475a48a588722b1a1e4c26f114a3a8c1e48ea6914b305c756477787f6198c5b284a7114a43543bb826b151547de2fd90c386ae053272ec6230b82430a137c26f1d291fee26c87fa992b3aac7578c951b9527760e2875e812b2d2c04a8e5d13b944f626389bd170249d48fb426f9d624abc743826f1d4e4adc57a909f22794ade451826ea55f09bc90e92af1d514ad625192b389424ac629f84e70efd4abe2fe90fea133426423846df8dbe26f257ac35115e9486629f9218a24b150c41c435b8cd2187c27580911102449424d835b16f50d3621c834ca55b128c92484a0a5530fec51f52138cd2198c76950e583863a443af4ed78c422f5274dc0f7003d3a4e36786d51dad3a4614d8e26873b13ac4af439b8bf244ca1cac00d07360e72137ceb1072a09bc74a489f913e3a6a137d21d04dd3a3627586d712d526461fa83fd21ca349a137cea31d4e26441378ea51d52188475583a5070635da137ce8d1d1e3a2c1d2826f1d2237761fd8ad684df0d5c55c8e9304de388a4c8cea31d4e3774909899125524aae3318eaca553427c3109233833217bc7ed88791d5219bc756521386ae3aa26eecc171d510e5690e8eb11d4637741ca8e871d2a3a9c7558ea91d5a389c14d8a5d071144f63108eab1d5a389c0e1866324250e5674a835315723a1c1ca8eae9f9f35c475acfd319950e567558ea90386389c14d839507562be46654ddd9d4e377489e8fcf1d423ad476a84a90da60d4c30e8bc720e63b427e7d13d1bba3a9c7518fcf246612a475752338cce1b5c30c81991fb63f44756513d9d6237747538ea31f9e411e7569047213f1b3c75750478cce18645aa85ef1fb621e43378ea89f9f0d4c8394ddd86a62642531c1c10ebd297681b90b490bf427c42f49cd8b3e066455790271062129c6ee817e80670a0c0f98033223d24ee401877907ea24ec37945058c160a0c26c8bdf22a10ee631583b900120e74823850513991c6627583a911ee1c6452e4131888608d409847cb8f9624c23f8d0ed131a298c0f38311079648cc7e782bd227a11fc01e45758b1e15d236fc50309fe13e430384c724ea42641a7464197461fc410744498dbe19021cdc449073523063328619035623042cf46ed90921bb2953c60915b54a962fd9132a54709ec52652a187561d6a3fac95f08721fd294fc355029d2a860da8aa116f94a7611a909aa537197c7da5299897a22ba261c551098541c630a83a5162d3f7e21f816a968f08d45a343c98cc60fec7ef43c587920f124dac9b51d1937260598dc897430fc45b59070806f2e8401b4bcd885e10ac26384bb179a) (ReplayFast.packedGroup 6 0xea45f0438b90820a3454f838a9c4718ac5a24cd18406080412b8245066a49ba1ebc3d719a137363158ba49b93071450d4db7874e0d726b7c62716893556778814f1ddd3346915925092bb17f44ae8c00999f21848c24ccd838240f44b64c958da63cea601cb491a712d96676814f19d52d2669f814f1a792cfe2218d6a9677070c5a44b25816a355a4e8c0b91c8916de2db8a0c939b0e9c1ae9184936b02e466040658c46070464783a700c9269e3118e2c934b2b0c4c1c0bd1fd5246e48d81fe92ff177c4d2923692bb28f44d348ff8cbe167a3b5cb83082a2b44456872904421dac34a48f18c4246ca22ec40f16460fc42fe845d06e1137e92084de913f1b5c7a540a181422a7c2c9c2df04050f5e22583d689f323ac2c984ff09f2384a3b7c0b5017236e239cc567094a128c294840d242244522c9c5cb11d6159c5c384ff13a2164c3b992430edd1aa605c8e468cf310e441b46718d5208021cec3f514f50e5e1ce80c303b63aa41cb86d70cf10e5e1ce8ea703b61b0406186711d520e5c21c83770bda2d947558e8f1d4636dc3078b148ce30e740ed8739199e19c239cc0c303b63ae4315839d018623fa33cce950c5a3ac2228c4d902c10e767538d7d2072218422886790186076c7548e951d4a18b41ce4451872e3a9c6be8c2908a119e606181db0c5e227c1cb81db0c56183c7538d7d08a2409c81b867917aa2be4668467983861a2c76b8d710e72332a1cbc9b50187076c33c862d1d2a030c1cb927503b619e43158ea51d4e3a1c6be8bc512fd0e5e0ed86790c5a3a540ed85f11d4e35f433c839701863b0c307862b0332401c7478ea31bb21b045e18c94872f19e40618ea703b63b0c3158d7d0be23a2c71183971d1237646e446799d623a9c0ed86c1018635f4743867912ba3554761860f209e15fc7e58fc910ea066441e85f50be23a8c6ec913d130623c466580611116129c7e98b3e91e317c46ec860f229a23c24c1d1a51d4925766aa8ec3209e2572478cdcd1d7e09c4478495d8c1e06642f8895d1d2e260c1d581c7167627324c1c5f500ba333233cc0c31d62412c7588e871afa030c75381db1d86183c8724397887221f2061c1db018635bc75381db018635f41cb8e2b1d4e076c3608e871afa030c1cb8d550c62183c2f88eb11d46199c6ec8dcb0cf22c947574679898e459c4de8b81130619e43b58254872f35bc7498c030b560e5c8e34e939aaa3a94333895c81873a9c0ed86c11d0e35f406185f50c563a3c2f8860f1d463a946ec843903862f0c64a88111f963f0c1c0868b07523f3a747cbc51d49030e6be8ea703b61b040618e86932330a42cf439787f62642061c0c3072e38ae2d5897f97863a8a1cbc1950c62183c2f88ea308a237648139037203e25fc64a40c3832a18c47158eb11d2216ac0e1860f24520674411881910f20e5c6e580c30cde0d944c8c9911d590e5e2fa8999072e000a715c1c308a240dc34580dd1ae135f63608eaa9adf18b474a4d558c5e3a52667c62b1d49300e74a862f1d4927364e68ebe967f35548208d7c964b09c48a688f092bb0e9430785ef1782218425384a109ce25724bfc4c712fd23061d58b2514651b060ed86c10c4a3ac431286271d4a3a9c47f860f0cce23024a4c43912912b3611a88248d83076c36086251d6127a64de92b117011b0675381db0c4e3a944f486c094570e9c8c08b3f10b127a684f8ccf12e3069c95889988d833a9c0ed86271d4a183c33386c0873b0e7475848ff8ce23aa23fac6d711fd1c4e38a87130fe9252634c84a725691d5e1d38a0886171b0c40d41dba5760d3483681db0eae3a9c3588eab1ae2252475941dba576076c18590551d4e3a949598cce8d6328ac754434da4fa076c2fe92ae86171d5c0ed92bb1d4e0d344b88eb31d623a94755904f0cd24b1c2bf8fc91f96170443a86b11ae2478451f83a107ea0c2c4c146b18cd20dac2ba84390d6125c60ed873d257525268ee903a8e7b003c404434d8eae076c95d8949069a300c6b78e931daa1b4476c434da576076c3ab89491d4e0d347598eb11d4a35c433492550e7923062bf8fcb0872257c06584eb1c550d3695d81db0eae2524753836b1d0e23047598eb11d4a0d3475448c19d4e484c5b881bb047e002c4a48eb31d623a9421c922111821fb46e582710a7e2e047574949801e25223abc75703b6228c95d897113d23a941218d711d4e10ec5b28ea916a23aac7578af51d0e065c2ba82632566372c1458271159927a695d897103b62bd45a882430eae3a9c4c1c3511d4a35c47558ead0c2a198c2bf8fcb23c201741d48cca92e3076c45185ab0eae076c95d8ea724fa43fc4b887e90cc635c47528eb10c3e46d23abc1db25761d5c5f9927c8eaf076c45185ab2576076c75386670ead25c657a8eac8eaf228c3ab89711305075611e81d4930749f400788a321fe27a457a84e71d623abc7558ead0c261cdc45082910a5d25c60078095130625c423b9112962b181c26c81f306ea0e8458a4d7b84de201a5f9c00f17e51cf67548eb31d4a389c279873d01660e843e08dca9adf131c9564c938c2623c22d5d09f1d610dae005823f0b5623843c7836a93f71b5c30f88ff8bde21841ce48fb8c323f7a3f6c619065a06641699007214919c636b8eb083b7487475481db1d45112636887ec83b7076c95d84491d4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f7c31183950492081401782e30252014c8258e2d0f923cd46ef8f3b0da630d486047c9a0ae41e421c889707422adc05b8f5f1a6e0ff43e44ab798fe07ac55b50799bca37ac33384390da6125282bd22f0c9a12ac7af4e2d872a04a46538053005e0e547ef904b025238b43118249040a10e444b83a10716415c21c862320f10e2e5558241071620840f58b40a0f302dc7ae8e4b07f62f1c3bb83df09e63d82716c3950492081455582310252129c0b086230872415c2558f5d1c961ddc71650578cce37946f487f50eee37b2825c1290b5140ae6708fe58c3a2b827efc395005e03740948e6993123d0a703c0b3198136fe0598e449af7378467fc0b31c8d33461b48e48999f43dc0379230994f268c79a4ab38aca056c0904a599d7222f66f280b31c9512562bf8ff11f9612541c245a98b5239a40598e068f033f0c8038bd4872b0e542fe8053072e2acc6ec876e872b0e5402989d1072d0e56559839500a60e5c017851901720aac66045198c46461452c88190ab9130e1fd8de8872b014c1cb802f194e333c5599267072a274400686270f02140c05c8e511c9e394c30e88bc872b189c261851907292ace55980531fd60e5a667c0530d520e5a653c05318b74a0c1cb4bff86a23f4a5a7cfef20f12cde32f8cfe9567014c545c0bd072d29663118a5894d73d04724819505523d5c286829b125205447e98ce2929f00344a74a59999e491a504c8330dce31fa4e2cca7021e35624e1ce5d0afd23be3c38a8a851f04cc2b58a67051e481c4444807966e049a1cdc2e31556222487b856518310d0e05b8de6805f014c017839706862ee40948d8e86870d0c029802f072e0e6c5a181291eb50e6e40388ef0c2e070c333823520362bcc1cd882291df0d0c245c0bb1c990da60598de286870d0c4038053005e0e5c0ca848b05c62aac1248cd1095e095c2b58245063a0c8c19290f706d22ffc6c743698a7e188c47783690efe189488748ef9b7e198c81584971ffd122e1a18053005e0e5c0ca82e31556092466884af04ae08742b5824506460c9487b848b113b29647a1448b86a6189c936889d0ee10f0631385fb0cae14641e08ce4873712641f14343900e014c01783970686199c1cd8d8b15ca23bc6cb848b1b1e15ac53384e708a6257c4e18d9491df199c2fc81950c4a2d446c48aab156212bc1188d0f0a7e3974439911c8917199c30e87f51b2d0d0e1a1848b11de18945a88c171fbe3cd24e1c861232123be0ca8369095f0b8c555910704910da6333853f0ad621341b48f608917122c2fc86250876188c33382351cba21cc42682e30a7e125425787748917188c0ca88210cce1fd47b982e315560924369825711de19e21a1c48b13860d0a229cb6908a643d24e1c5f90c4a44cc60b8f42868720842fc843f046a44cc1a148ef8a7e316a1a1cf431e963d242b582e30d9e1dd43ca834290430b8c5a78aaa891717e40ca882116a244cc7988aab04922ac412b8d33048a2704245901e904318742fc819505c62aac1248257048a0c8c093853f22662b9444f883689171e1c245480780a600bc1cb8807025304a4533480780a61d767a7866f817639222d4c0b71bc5168631585f68afb10fc2d0455d89ce29ac5fc44c7874e11a621c86671411106e2798820805f00bc45541138c063762017c0b9005e014c4da81c11c9208d421f868b1046119443c806d022621321f1c87910990efe33188ee873b1a2c098882309ce21e425282b58a7e21320afc6270bfa25a41db9099098e12ec04a857d08fa275a08ac3bf0a0618ac3ae41118a7e2e1a017d04b130600bc3b78623022202e472682b51aee39144308d7a822310ec3118195244202e47228111022a139c403885910ba3f6c43a866f1c9e088448d839d00b1045625084a5094e12fc29f855d08d23f840538e4f0836209a088c0b9021a346c1fe83e30a7e044c08881150946057c55989c50b52270a1b4c36910e50f8e1fe8fe507c60c26273887109423f6c4fa42b5838610ec31183a5056a0c248f0504b80a64a0a477c3fb11de139c8dd402f93060d5c01786a888670d048d59134877f00245c38503077e10cc2505047a0ae2132820c0b51bc116d62da90aea07b070c81cc2350cce406a2c6c7710b1a1e4a812c6d70da63dca80fc6d31e913f7e3338235087606542fc8e5d10e629ec8ea83f51a6e088448d805886d308d421d86231f963f0c2e0880706d21ea27e7c66325512d063128b4086db180c1b64ed9888608d472e4ed785221ea2765c6d31a7933f611a88f98cce23e21dcc3b90c5633f2715c6cf11f522f6367866311792d3606991ff01b12bee8ea90570d1527068ea866710ea1c32183cc9b1202292208ac10d0a7e045408981110eea1dcc57d83071381269605c8e3481030eac60a4053810238ac2b6902d1d8a014c5f0408195863b2c4d28081032a2d3475447e584161f944984ecb97c238aa716cf6109e60a6c1294e2b934a02045618ea882472b1c66940819c5a38ac8168ec50ada3b2c029c2e315560924040805302453b2e0ca8b4d8ada0b8c5558b4d18da0912761c6171e893aee1b083650742129c29e4a89a05a2a2402982489d7302dc75ac0bb1b713a4e8138e729d1f10bc745c5cd08b53a2630e8a6292ff25fc1eb4e2d9c562f868168aab17c20922715c9a524392f868a08a789083) (ReplayFast.packedGroup 6 0x31c45a82b505221cc439985e307790ad60eb8195202a0ad483e8d9108d6360215ac195202a12d44ce8c450712208c43c82b5170d31167b586d11ecd267677786d11de5031e341850309c6031c14887310e6614ec1decb2701d60384077899c818f1a0c28184e303ae0f7445a80c720fa32ac7448d80818f1a0c1ee88b50a06075c0ca80b9170e031c29f855f077a493c21883e902ce21ca341caf90d05232633186691ee11a0e1f181d707ba1a0c45a88c90c3a1d7c2cf90370f5231946c0468387c6075c4648682968711dc5a148c9853618747788d9719fa33b2341c683076e2d3c666809513ae0e6423e8b428d070f7445a83e303ae1a0c6228d968d07075c31088c90c4219a49348fc9206e211c0cf823103fe081472d8a631dc63bb477787790d05396e6758cdf19d20fec40148c99de63dc43318a6319dd21ee21f887b1192396c4264e839d0a1b447404e418daa3a0a70fc6d51c3d38fe05c8e3e9c7b38f405c8e9c97473a8405c8e40954b2a945d15013a50e1b3c2d58979817239421c3c387209a11cc4bc4917922e3ab27f4c43f1aad37566ea8fe5816638d27efcde91e3702cc7274edd9c9a02e40948eaa9d331dbc6e54e8d9c8a36fe05c8ea296cb39440598dea951736fc6ef4a2f9e7a23ee36a8f3e83af2ad40eb8e37017204a474a41d783ae23ec2818b870a7e21b478289991b0a3c3478486d1207523ee6c28b6511f6198c78690531e16184c7e48805087e49ca47dc8fb1e0e180c6ec886c88b3173c22c46ad8c5e0d4c56243e387c61b443678f7687c73dcc36a8f74869b3dc43688f6c854f14fc1f141d7869a075c31382a706b22a2c1a681d7054e2be4933886d0bc23c1c6c28f0b1c563c222f0c5ff050628bc2658fef21f50a9e4368efd076e1f020ebc00f118d06d600786ad0c4e074c0da831d0bfe075c15382bf058a178410d907e956f1d3c329434d956a2adc313891507ba04a41a6435b8dae0d6a72ec6d92249390e31388fc98cf182c6334e2d897644526ebc4bb243514be31188968a47003c29743b18a460ec209bc5d7026d37061ac90568cf3186c33c4b8d8c4a2e321b8d24d06e1304e2f88c12999b177c91b438d881a0e3231ec2710c792fb61668bec89bf180c26f47398c061ce25f9c62f17e52a0630f8a80812b189c04a4505806614122cbc40506e9011e2cb804698ff18748094c358b9e3c6a618c3411d311dee92f877a984f02d461348f18c4623c25f3c0bd24392f963128c16978f162494b40338066440a3ccc7070f312e061ab9042927f0d4c8b7449d893a24fa356c6290d590c0e181912c82e705dc0b9437b89520dea5bec5ff21052da630491509053187c4144b65956e3c147b590551b223da421f81ab04621fca55bd069156e0edc3e0886c969f25a43138bc3012a13fc1db85fd2412275a5a1c627012a49144d783450e9d0ef61dd83bd0aa52ade834862711f62a2e28184a5094214fc2538c171dfa3f8478348fb9b0a3c3433490531dfa3c2c21f861911f606ac0188f0704621ca46964a6b8172390a2a5c0b91b8104de09b854a8aa70d3c2a9849f0b2a46e24e1cd630166355a47cce53016637b246cce55016637ba436ce370166375a3fdc5d118611fd62e6813b0aa646e23e4c27f01e11dde7e98cb68a333f4c66f43058166379a137c0530a3105ce0b9826f00a62d0c288417380a605cc1828f5b04de1466094851181720e5a137c51102e600bc02987771c9a09bc1cb856b14ce27bc27384a70a320aac8c58cc117ae391228cd10b1c8a0aac5c08cc11dba1972137c1731c9a1ddc1ab85110c4600bc7e98cc10a32461472288610ede09bc47b47b38d4a338a3bbc3051c951c4e7e98ce08a23144401783571fd2391a288c305005e03747a1448f816a379a1d1cfd319cd0c1605d8304872b48c463c4363909e0d8c2bf438b8dae3da2182c1731c9a014c5a18a8a84a7188430b8fa682e71f241ca8249040a2aac118802f0252014c0b982531fbe188c666830519ca2784333843909290c167f28ce284a7092455582e31fa6094c54f8015060a0c0c3b9855917e1094e00281eb01fa094c01a83cf079a01d408f8127026e1442129c1eb17c905ce3e48395049208145558231005e0b8c0948053254a05cc129902b156e333467292a52056188c2fd86db199a2d942fa866708721fd472e8ced102205f40c081bb04d62d3a129c80909b21fec03d816111b2047a0b9d2a50bf61b6c05f8249040a2aac118812917fe3f4c1c585f50eee188c47c848f1e9e31346248f351eba3d84333843913863974389884f10e6094c3d98fd117ce0e8c0b9448f97fe3f4c2fa92a510da17ec11886230cce10e44e187f51cba3cf47b7884f10e63f442478be691f317ec120874111f207ac21a86fd153d21b65ff8f331eae13ac53547778bf63cc47a18f411e8e199c30e83fb0eee3d2c44f8b55178e0ba480384a710d9270e31186670872270a47ccb4121e22df21c5c2e30f0e05845b4838b0ee20f3484b47c9872a00bc09480530f922ffc61a85a90c3a17f41a8814d17fe2aac118812918fe339483588f898ff17f41a8814d17fe2aac1189025016e23e465a4c3586a209241028aab04621b6c451926d0c1e227455b8b65199a33925b2cccd1d1a2d9255bcccd19c51f261ca8249040a2aac11881291fbe1f2466690e68f93)) (q (ReplayFast.packedGroup 6 0x1b546c18da71b0e070c81486650b3e40dc7ea8d66870f094c0f88019070e13fc6d6438784a600640f886df1b56369c39b825300320e1c6d792c50c710e1e39b86cf0c2618bc00c82531b0607c41c38af51ab636a413885230cbe324c1488a6f1141094e0f8850b00323b9c0f8850b077a05cc0f8801903ae151c72181731f5a3e9c12986df03863eac3688b468a8f0ef400c8e4902ce05cc7ac450b93563dfc93084a489ff2fcc0eb43bd877a07c427f8f7f241e112c76d43bd83e20ef428586c71efe483c2258ba306cf3dfc90788eb081626ac91f924f06ce22ba285c3bd0a1600640f881d71ead142e0f880191e022fcc7ab43bd83e21c1c27f8f7f241e0fd4207840d11d6112c28589f30779142e38390531e0a34b4783820b0691112e58685bb08961ff227fc0191e021cf40f844f98d9e3d52222c53f0659108e0b38f5887771fcc4ff8231086206aa0f8c4f9088a108c1dd8d991b0236146b181f11b2e2e1c2b48c0e83e3187433286d5203a07c21ddc4f9088a108c1dd8ef31db638d405c8e870ad22e1c0b38ef0877713e422284230a16151c2a98e450c3a08d433286bd09fe1b5472983bb0ad22e1a27fc4ff1c4d1af635e86d10daa394c28184a11ca2132c3b746bd8c3a08d4332901b0382288c0048cc08aa7059c2a98167046a02e436383bb9d6218ac28187df170e1284004854f094e332c91f8641249e2a4c75583bb1cc1154e79e80b9170e15a475145478a163bf471b866501723a542b48b871e16414c30c84fe8a173c3479f8e55046a02e47598e7507ea15a45c38f7712a227e441144ff8ad239d41fa8a06873318ac2818b871d9212842ad83ef07322a4c19744f988b21112238d1eb0ca911660078a22888b00647738ab5084600647998f011eb2363433282350c3a11147ab81671c91111600c8f011eb2140c3ef84a10012129c67181c10c82406c7a886d1171a3d52211c4230882159c02985cb11d62e1c27f927117a211141f684f9099621b2220c56706a618bc0078b9d23be23ac2e584ff24e211045e884f9088a0fb2211c01902524a0c061402f9b0e00bc6c143c196da116458143878c5e003c2a384c9070e11c20ebc62b12d22a943158503137a25a45c384a10abe12ec2a987270766493c3c8900f066e1d4a075c4cb16d1031e62f869c803300646b180eb0c56031c1a98ac5003203ac6c9850301662e1c2508d570a7e129c8ca8fe11b1103ae0758019022322ac0948d7081d7031c36e81d70032031c088861d016636646cb8d931aae0a6c0758d8902bf182c6ec40eb8daa20e40cc8b3d0a7e3f6c2738a13093d006633380190c56140c0eb861d087e08d45c3853f08460fa200cc0190dba031a00cc667003203ac0949286803303ac0eb815f17861af42448e4f1c8a10fc11a90b507f6142c81b88a718fe01ac34586b90d7600640dd83c11c991af607581d7017202cc3dd86bd1d1a297484646bd93de464c2538a8b1fd21af23ddc917232637a20afc1d701d60f743dd8b4302be393c7288e4d087e23e25a1c7bb16852d3e0c8914f03252d0e7288e4f1c5639123ddc0c703ae2d0c30587ba9687075c07583dd01661eec0af8dd91bd237ac6f38fe911f308d4367880a8f77188411a87bb12a1207e05a8e2e8f773f0c81b857f0d9e3db485a8f3a8b8b02e46e944e39f021b447c244b5843244d2235c6cf1c3d03ae075862b0a06075c30e8235170e14fc42684238b8a21cc3ca8fc31dae1cca075c0eb096a075a075c1d708462e1c29f80ea8847031c0eb86670c3a11ac059823509c6066c3d481bb2206108a271c43f1046207c43c8805109a1adc29f81a711f21e5c46c446b83ae0f8c30e8667169d09be13d90a8818f075c063826f071305cc71a426f83ae09bc06342a78c3a33f20b3c29b02cd089e3688e2082cf1b5462a41159d061b3c72040c783ae031c0b38503133226f45c682271ac636246c88d570a06128408a84a7211232aa113c5031332065480a82271baa199c2818999038608d4579901b206e21ec46c4227860a3932088c3dd0221059e0b38d971b32360433481d70c4249a481b8d6303e31b54310829b167a298c1c484e71956138c6c84167818e075c333861d096a319421f823502ce3ddc43d850b206e2d0a0b3c2350daa254446c8823054e069a063c1d7018e183c315862707c6199c2cf90370f76031c313862b07c6183c0eb816703e23bc42358ef283e340f40eb41679ed211ac7b540c783ae065406381670a06089c6c88d991b0241f46b186170cd2070c2cf90270ebe05fc1488c050fbe1284398873321c200242f181f1164e0392113c0c702ce075c3ef8b87001214fc1138ccd133a40ea666c1d7018e059c3ef8009044e2e1c29f8235208e2bca113c195202a3bac6738c4519f90096113802482cf031c0eb83e30c3a199c2cf903702ce1eee6cb8d911b021a0e4e58d6282cf18746328e4d207a38d2063c0c717ca1a0a075c84d0f7621cc07581668d07075c34183e303ae18743338ccd1b2e36646c0829b167a298c27384e3195533360eb8c658c3a2d3e2cf850b206e10fc11a8b438f5203ac03641118cd24362063c0c703ae0f7445a8b431ac6395472886d10c3a10fc0888ff09687031c0eb86839ac612d672a8e5308d710fc8b643bd969e02546668b4312a50ad633186691cfd031e1ee86830a06) (q (ReplayFast.packedGroup 6 0x36042248dd512e23bba1b5cc3d24322fa2121c1231dce13d41bb8c090f7507de60b8c6482470f6c30d84f506ae07dc21c86671de6048c1218edb06d634ac7e9872919a608c46478c1d10ba3bac4028be5104a3bc21b5c6670872186c1fe8ad5074e0aac6694243847e0dac12187290c523bc46958eeb0daa2eba091c4390c363bb41fd8fd3024511161d382a587fa2b5a0fbc3db0c3613d41ab83771de6432c77381f7088a0a945f28ef11fa6334c1d384f18c360d743be444584aa0dac31682d3176e111477841f79dce3bcc1ab83771dda07dc15284f106ba0e9c7e98cd289e31d9c0488d5483ef07dc77343db9dc613c427a812907b613d45618ee689e313c477184f5133a2a4c6ea44f18f3613c477143db87ba0f6a278c4f50cce10e430d8dd5083f132440e84a080c3018425d84f1094a157c20f88e7883230aa278c50115ee13c23cdcee70f3613d2465c4c9137e4134198855b1646232a3cdc6c70f751cfe5e18b6f16a6103449a854f0e6e12ec1e3836c83ef002c12a823f11ce07fc47086c70c520b9419b83390f360c640fb822f01361cfa3fec3a70ff936a625491c097f7088420a8bfa9b4f13ac1774d8787e241445b58e8e90bf217c4af4d83887234b630d849499fb084c0ff4cf59e264142666c5fd06e132b629f84ae992713cc14d885f01953246279925a98cb0ef45bacb75045e080c19c82e498bf189432b4327884217241108729064e0162627c5d70b9e15ba61ac63316a630b61c6848108b5305e19a8341048a238260ac5af189e15ca603c80d180e200a266c6070e861332607ca8917c13036223869e97e70fbc828856324552f461d391b6975f0ff47da4ba38c52305a263c61b098d0fb632983ec86b7150c1ad49fb8cce27ea5c6d02d0ada47625c3c3d312252e0e8d1836096db10c41fa8ac6905313ac4144b43874e285a586c097191d2bde1e18af687b74acc1ed4b03893a143c2dc81208fe708143f94acd98c60b24616488b8fd640c442e887311152b165e1840d0c662dbc1c684811cc20c041b683c7224e1282552c68f20a12a4e3038dd8950f1d34489427589b209d252ec3a90eb5284e2648274940f1d049114829888608d441449f988862b324f9c443150127461aa840f08aa2c8a4dec75312c2173c60649a58752285a152c2a51dcd1c660e28718854b269415244f589ea3ba247cc8f91159269676d896980a6432a49ac38d09020eb247ccad1082a1ca45c182210d2b2f3c34a48cb87de05048a2922a918f2edc94c8e60914312fc457473d874a1cf23efc5ef10c2206480c473d8e7a24d2152cee71db61f7c67a8ee500a63bcc36c8eeb054a3b8c405c3a50ffb0d742f742a580a63bcc36c8eeb054a334c8ab8d8122a62cfc77642a580a63bcc36c8eeb075207141528eed2482232a3f9c3f510051f7e77387bb0d8e3ba23e0c3a918291efe20691991bae09d23ddc9a51d0d1cf65378aae8e6f1a3c70983ee8e23110c8b646df8d4a15fa35ec443046a30720a3c2d7028e0482356c6b9150d0c1e1fe83068d3b0b5c0fd45bb8932124c7f0449187fa12422b5ca9f0405154e33386111631151e20083488a47199c4a5450b8d7631fa281c6190c223ec227fd02520d5114e6488f348883184430c8f2a844f089c70e410f821e3962211c6d51f050f6e89080c2878330a472640a381461efa1ddc6671e390e6636e8e328033037400c43878cce199478f43698cbe3cb21b3c0b31bbd0a661b291c10531094e1fe8c20836b1b3c675402f8432246c8224019805e00641298d7082cf1b3c6ca402f9156006601781b500320d9c9078f7f08961b1c1b48eb11d2a059c7134369805e00640da8f7f11d60d1e3638eb2805f06d4017815f0edd06d600c834704a60e647588019068e094c1b481b50732413c1c38e251c623a4462a4387868e094c1b481b51d66059c74a41b5868e00641cc8369005e1fcc38881b504a608c4218904f0d5a0e1c38884310fe608c4007862f07763b344058ed0870f3b3c4058ed2868f00641cc802f00320da40868347077a086c10c820513a20e1c05c8e531a36393c36a8b5508022534801804919810ef60ff8201062e2ebc55e4387a00a0da65618018868f0064017862f08820d1c0da8b8107c61ab43f982310e2210c405c800f0c5e0da41dd8e5486d339e44058e7c868f140c315802f001e231c1a38b0d23be402c5b6869d186a0f6a129c6c70031031e32f91c0803300640638d8c846f299c2b58452818f00640638e48845702d475340c78032031c017860b1bb20da2087c0b31be5031e01780c70bfe44ca063c019018e043c7998f571ea208d428184a10fbe129c004864119c507c673886611cd9075e36a8f58821f0064063810f08463922087c01903ae3922063c0c700323c0400c822b0a063d5a063c10f003207c4780802f018e094c273823684a7003c31783c10b7508de00c8f511eaa3d6439b863883e30064780802f0c5e2e02087c10f03e2006427c8619005e0d4c317800f0456031c0eb8ac509ce39647358e6f198a39b41d5865f046d07c600c8f0083af006405c81291d4d043e00c8e490032043c8c98368821f006405c8ea6805f07c4285825303e200646c1802f12d2043c1db8bc31b5a32b43e08dab1ace356c1388ab51b0e18840e0925c805f00641298387005e36bc0f881d71b5a) (ReplayFast.packedGroup 6 0x94445e81f307422c44221846296232e5405d8af59c9e198472a48bd95ea110c1bb861904a217bc43088bd15024a4257acb95016e386a536c25119ca33bc6d38cec835f006c0d780448ff310c47628afe8fd740fc7a743278b5244442b68b8d1d89006e12187f900360c9c3f58a6d07c638c2536c62d15e91fae00d832704861fe495987eb11b21b445b247eb9192186c8da44c78da238c2193c7f902520112034ce071969006e02287f904860ddc094896b003630d47aa8f590da23d641938d35011e0ddc57f861b05de19947e487eb00d203b4724401b808a1fe4094896b008a217c7ac8f531eaa1b44121837715fe065c1778a17098e139c1d490271622006a4b5c04510be338a3fcc96b0ff229b47b18669152e3394121861b234a292c2fe8f5a8ff3090c4b583510ff2180c58e84ff1bae0d443fc8603163a13fc12189a912d52b163338d2c8ff3090c4b5843b008a29b46728f5d0ff234dc725839b159929b6121896b14631dfc4d4c667087634b24b5c04504860ddc4b589a9186a1d724dac0bb1e9d26a673f875c92d7090c4d4896b136a3d7454b89a522b63d6a4dac24312d6436c4da8f7105de13b472749b592d6436c12189a9134a26d200dc28b003526d605d915b1c9926a66758ce519d21b4c3e984ed198125ae022824312d625bc1d4835108263d547a78f531ea21b4c3e985fd09d62c747ab496f88263d547a78f530da6285a4b5c41319c508de1ab8601046d23fe4cc9253034d15763a086fb1462451a1bfc3a710c220642ae837e915304cc2d243ed8e8217ec5cd83850702139c1d09257201e0fb238dc61b12d501862fe80608cbb186c2bac097143d104e5f0876b205a104c2b6883305c62de2263c61b11fd0cc621d83a71151071e7aa8f4f0ec63cca022c24306ee01146b88ccb072e0cc45f38ea9178639b47518eab038e39cc3ee844319361c6c6938c0b0ae90cc6121804519960e5c90e8ea906623a8c5618eb324ea27d2198ceaf04860e5c6658d7106ee2b0c4658ac51d660cc4323828b1b963ab469382710ef2023c105896f230e29b2022c8ab0cba090c4c180450172131c724476f99c6287c79940459306090c05c8e4925661dba00dc3a11ea2378c314827115de06ec00d914b008a26a232ec3550486333436d8e79130639b44da80b91d1a19743168ab91c9a245c2218e9b838e459232ec37713b602e46d78ac30912110c50f889710b2129c3eb8fdb09420d84273858109e2071c74d865c89e33da42788f6a9cf32f0c4c14ccd848626d44c18ccd01722b0c7288cd51d1a27d48954cd58da244aa666c37711961dba562cac31589287e30d8443191d27d630d8db7143d20766db8be8860f10ec3b44243860e090c7724307803213d4121cccd06ae2ad46c58e791d9e3d0467f8de1060e017440e8f471c8e02e47528133048627d4798430786ae34cc02e8ce11e822bfc3fc8f4702263cc41838cd49d9f333455a8ecd8d8e3a22630cc6318c21eda66acba31e89333655a8e6894eb0fd466649138a76244c82f47c989b207cc3db87c918c527d61fd857d10e23f6c4fa8c588ff3221453a87f896bf132c62c424382662f0c121481d84720884456910119aa237a22ac12116be46e2198c40f164611541f883930662232c18084790d4111561aa840f1646017476683f108aa16bc40e4ecd86aa103c591805d14460fc4764c0730b5e08a2750c40100913a7629c83d89b0310fc6c04e9395ee3d8a748c0b71ec53a3e33286671a053a263548ea49d0f41047524e858176394211bcb1d046d3a0e1fe8f789cff10348164b8d971a2dac8824e7d8b22136a2ccc56d205a16640924e79956a39e47a186a91cad39e655a89889ceb00645f74a419ea23d4c7998ce30d76071c5204e7197ce31f2451c65f1c9d06be4518aab035e2022736c6292585396e21f8d9c9cb30be40694e5782522b0c1cb48a58c362292263ce45098e3302715c4a51c56128a721c9db0701390667484c71e7138d67a686d51e9538ce1f18e330daa33b426389e91e7938ce4f48cef098e3cfa718c667257d186630c861b1e95244e2ef89129c5f0e9c53389ef1c57139c253910c8c3f187c7c786131f11187e30f86151f4d075e0eb8f569c4b00640918ee49c3f3d6c67287851e852cde3338b369c3b02f466548d1817a2342187c861061d2a7605d8e62802f2a7400b8a7a9baf186c3338f610bde21848758e4a9ba710e44424daf8c2a187c7b44dad8cce360c3bfc49709321dfa3c5c78b1cad2a962b08aa4918b3a4c4624275884209d26d5d26b1e79360630c91749aab199c3328fa29a572b2c7ad4c3d8c364a3a5f8c0db0b122fc2615c15b0add2a8630d8aa0975f02ec7334b9b86aa2ae235ac6190d692c1e30d8b070afd1e663cc8fb90da23ef2238c4710cad2c7e5e3925695ef02ec72a4a878bf62a1a550c6190c223e6a54bcf630da23d7a548cf11085e0fba357cf5b1e6a3d747e38d36879b07745a083cd15411a9e2ef8747078e244a351cf5b1f6a3cd2230c6a715222a5c35184608d4f08c423086af0d4e2c7a566c0b31bc90f5609383d5024124d61a8805c90bf00646044147828e049a40ecb231736116a3ddc58f0add1e6e279885e8efb1b4433c44498a661caa1edc3a5235e4462121c4c9159a4002091c4f5024604a43dd412389ea048c12186671de6)))) (q (q (ReplayFast.packedGroup 6 0x1726303852509b22a3c2e4441d8c0610722e4c01b182e28f4920840f17e63192210c3530f92000a012c0030b9210840998057004a2842390c72112a5107620e84d506e921f64eb8c01012a0af423e8bd890bb10c44ff48218cc247023fcc23525411f4e16b8a208d2f180c21088ad04420dd402d86970b2a0be4336464f880a102c5ec864f069d1e3636388ca8edf1324826925309411d868bc91b88d6f12fc0a0465da06e01b230cc66923690ad62e8842e83e30ad40f845dd814a48c22dbc7c91011059619a8164892b10ec24a44f18dae13ac4d482ef1a0513062d9816487b7184485b42438c2a0e94447406d90ae218c1ed401b8486048c00d8c1b00d90df625383f507de10c41be44b9964a35c2247c357157101b60368bee890738c466844698cd244aa036c48300d90fb62478eaa84eb215c43183a51792446211ccdaf04a217ba0eec0bb1ca21f4472641af9ca647bc726406d80da006c1f681af219208e40db8251104213fa0d7c24306ee06bc572806d04ea006c23484b91e9e186c33385ef10fa21847ad83810c52077446b85f9074208c432b86b9160d12e61bb8ae501762b14724446984860ddc57284691e69075652b8f34836f18b414f81b683733f2c4f941b7800e06dc0ea81b88957029c35044839836006a1e6c401159501b600d8c1b00d903b6200880280db120c2f682750486006c02283cd1e6a3d747a7843b20e20fec7ad89e5147e235c4398231206201b40768e4a879b090c25586d30bd617b412180070932125c2498fff221a1fac7aa83a50c5a0f347a844ab8efe3cca241c2750036090c2418f351eba01146118f4e8907090c00d80450176071c6c18e4888d32b14799416782ce365a228cd3d0da23502209c6cf1bd90fb60d78983072d0fa693a8cd512f10dfe6138e98864f13042b388eb0b6e38b2187c6d322e109d649a801a846f199c22841c78cce120a0d7c0450035058605e8f4e812322cc7a74045800e288a00dc16107ba090c00d8cab06ee2b9430d8667012201143ab8d88808b011404881610036090c0d789e920fa38c20d7d18b1385058600d8d8d008a217c048cbef0037090c048843b035e006c0228161038e08dc333861b0ead08de21d823708263cfc333861b1e761b448da42378c360ddc11b8ba31e7638c479b89db061e390a0e3c243008a006c0d7809102c210ec0e383a704ea199c8e1861b0cce0e9c21d8c8f112e2c3442e849310ea201469b8f6307d21d845ed86b684eb0e9c21d86672386186c1d38c8f1f960d8c5588d36838f10ec1bf416186ee337c30d8dad19ca11a47148ba319cd0246022816106ae06bc00d824306ee25ac0e383a70d8e2bfc30d8a1f112e218425389ef08a23d6404885ef0da23d5c7aa862d1571071e3638f3282c306bc00d804504862f2c13a8ca7074e071c0b083270c5a2e6c40e865c864f0ddc30c82510ae9058630d8160838f071c240865c838f186c0e34275848617a413a83a7064e18040b0845106aa36dc58e881707da0fd425c43ed874e0ddc1f783f10ac6116c23a84770d260814462817d03762c84278416186ee05843fc84a7112d0c9e1d385e9038e17a42218665112e3f747ba41c7874e0ddc3fc8c8f10b23f6c5c181c684eb090c1bb8f330cca302c5f08f3e835f090c022801b035e199c13a83271c820fb4198841392e22a2a1f6ccdf20e20fec6118ce713ca139c53384a524ae38ca193c2750cce0c9c72083311e7604a42638f3e864f337c6758ce907f6308c4f286d109ce299c67742758cce10ec19383ed04ea3d721f6c43b06620dfe13a8f34835f006c121804506ee06bc1f68413095617742f586c71e662bfc0eb83a706fe225c45b84a7148217ec2ae45dd8bba12ae3638ce28827104c3c68ac31c5e3cca1f6c1af0036090c25587d307da118c40e84430edd20767a786d91eb11dbe1d385eb191e3f2c12883550ede3d740a78e9b1eb51dbe2f585ed06c5118e79f86d91e690fb622187d308c61f4c1bb861b0bde218464783851c861dbc79a84eb0c520fb479e47d386ee338c6748a6d117a2fa450b861b088618b44308e2907da339a255c01b008a090c209878d0bd6090c1bb87f9181e3ccc7a98f4f074e225c56384ab0802378c1cd8d348f1b1e3430d85ef181e21843b7478d981e120e32f8f528827303c67141af8036011412181af0826120c2ee86c70f0b3d543688f588bbb118c221861b06ee17bc4308c8f18123cca241cceb19c633a467785690da2277c3e944138826120686d8a968827104c2408f3516863d72240c4430826118c30d85ef0bba21846478e4488c717a445a86651e7e20747b8441399ca336c45e861b0886177466041af835e2b0c6718f331ea60e9c7178a16835f06bc66f8ceb19ca338c67484a90da640b430d865f18d506be209896f074e3cca00dc243035e006c4f48243035e10ec00d86671462186c7258b1515990c9e67282758efe2b120d7c01b1786006c0d782750c5a2e6c3ae42758486011400d81af064e0ddc23181f30a4a09d4241840d1a6a338c7a78aff032e3d5c7ac808f09d61e5c4c0878d130d118e87385a90c0e0ddc2068b530c6610c422d84810d2608148ad878506870d0c7ad44518cca3d62193c37708a20c9a0d7c01b048606bc231495b9eee19847b7446392b6118a45ecce50db233ba231c3770c32) (q (ReplayFast.packedGroup 6 0xdc615387fb111e0dc44ae80bb09162bdc1f28d6286e349041e089a90bfa0dc41fa8ce11e8e34cc3f28d8a8783490431189ff0b3e20a46778ce919d6328c105880314ea0f024ffcbbb19b6197c0e089531ee10f0605d86230782167a4d4c9a913fe3b0c4f7c9ef0b3d27fe3308a9c93df20a46148cfa93532ebc7b58d9919de35040e18d77011e0ea48ac493f8bfa193c1b8488f881e2c8c1f88a2313a23b22386c3f107de113c89845538c2e19844c842a7854e1d7204bc097171d1086817868a854f0a9c3fd855304a21ad42108f5b0e1a14941fa81f307422b5c7a1484d802a07fa386c52507ea24fc7ae850b0fe5108629283f503e60e842108ad72041108636c86b51ed6070c128893f1ee230dc05e8d4108421ac22a9c2a709b214941fa870d1aaa18742a981f3074215fc7e592b71e85154e6008f5b0aa61fce06e8d8e8e1b2bdc30e888e854f0a9c3ae43e58386254a153c4810ff621346aa82a706a23f4c4268d550ff60a9c57c870d10ea27bc1f287f31eb6070c44b8d8e854f0a9c06e8e4b0c3a33947a18a6301de1c6a153cd8f054e33921f2ce5b13520f940e183f506223e4a4f7cdb50c3a10fc44b894b03860fd41888fb2909b1fec4f78af906a22bdc33489ff1f9221d47e98543109a02ec9608d6493ff1fec4f78af9065527be57b89ff01ba02ec334861d13de20a42cf49ff8a8619a43868875109a2ee24f7d2c1198526a64a98d9c93073d5c14d8e4893030b7490f80fd0519253e0088808905f3ebc68287cb1a9d20a6813903717a91fce33485fd07662ffc6c747e39f1619847c847e18c2e188c7c447b382ba3d7235ac481257209420aec6d91ee1012605e8eac808f0654335804909ea011c35a815d13ee28041fa820509021ecc30e880306923d9a3d9c48106923daa3ccc027226905760ca866b008e1ad430581e513ee280484e864f04220a343d98a9f089e05743cc80b08f6718740ca866b008e1ad4500820513ee0fd40ca866b008e36644018d94808f00cc02383b88d6b1ecc35a87e11e9e0d4424080dd1e863d6c8d286ed9fa6339235ac7b30fc23d8c7a7894f0d6a0794305909d129e3d0c7af8e4b0ece21e405c8ea90dda374c69b47e19b1e1ece2408bb915ee19bc06e85430cf226223ccc1e7079600148e746ed961608640f08ae683e302ec0f846b58c463d0a195c6231311018e1ff8c20809306543fd860b0dda0cac03180490c622e92024c04900661ad412888f113de198430583b313510126335819507721e641ee89f714020fd410280490cc23d34677895b1ed63dd438c8f62809309444788049100623c42bf86a59e923d9c7b986a519d5012612888f100911e660ca83b904a21ad433088f10afe1f843a9cf411eae1ecc7a846b58f323d62031c61d06561bb43fd8af9032a09441dc806313ee28041fa82050d6a19844c146b587ba09444ff4063832a0ee4128866b116a018c2bf8fc30fe620bc7ac406384a21ad40ca83b9105e018a35ac2510afe17047bb8f6b087e08d435d86b48773045c88183b904be472a195c6ed0ff60cac30e88290fc6065428284810c1642744c086e925460a3450f89f7142a1e3c56488a90e5e173c3a94a1f943e2cfc4178f8c943f20bc7d249ab9e822cfc7a849818cc226044fb8a0107ea08144c1c80300c52606330857f1f8620bc3f943c591522e9c1ba84d5078922a62058405078a40d2414c1950a0a12047b58b3f1e991f8e0ca850509021e644c1860b0cc626aa3ccc6630902182c7a683b38c46292a195c7fb032a141424086ed07661e6430e86610fc60654282860b0656018a3f9cfa5217e3402031cceb1ece08d403147e38fe61d723ccc61d0c160cac0ca8505090227fa1d9c7fb032a141424086ed1d260ecc4178f5e8767017c1d9861709150ece2a1860b06562dec80683f5017a02ec5d38e27076622a468d46ed8ff619ac02386ed0fc6260430e89ef13ee28041fa82050f32200c7af861d10063d244148f728f3319ac02387e30c3a1e6402f898713ff197c02449ef8f323d644178f548fc719ac02387990c16198c4c0861d13563a4a3f0c60b13551bb63fd866b008e120474987e30dda1f82462c56305ba049a3f9c9f70fe628023f0c6250e0e017c4c386610c160d444178f551e9233ac4fb8a011db20fd420782050fc22d22417c61d0c1620bc4a9884903761c860c8818f04d6081446246ed8fc619ac02384810c4a182c1db8c0113ae1c84253866b1eaa49fc32991e90e6a1bb24f4c21113bf0b7414647e39d2619ac02384810c3a198430587e31357292c4d4c3dd1e862bfc8ba47e393ae0fd43308b188093182c7ac8cef13ee280456d8fc907ea08146a087e30091261e1888b8500a22a32023c4d903e6440c29282830ca2011c37f49838c2e188c7a24721980213544d58a3d0e4126060f2860b0c4e0edc60089d703e6133c55b402586a200924bcc6d31b511a9e31286a692df177c543496b8cce30f2030c01900c1254e30e8b4688d700645d8422788d6089a49dc0191dd113362e784cc89f313e47ab493582463b7a3cccc3b0f3123ae05d8acc91af00146b044418c3a11021dcc283223d0cae00c83b884df0cac00d41e583ca09ba465d06d00351fb633287ec918b1b4449d416d8b222f320aac16d02a9225e30e9038911f462429247fb9c4a13d23e4c5cd0ff5) (ReplayFast.packedGroup 6 0x284048433b8da634f47b68e5107fe13b486b40a19556028217fcf6d0da63d720d1c02902e6068c09142a782e613d20d1c02b0052068c1538e7083471b740d180290c1600ac3118377045208340e382ff0afe3d847258f4f1f9643aa106c60b13ee102c2028a01041a08444548bd905723a7406c827b002a248c10142ff817639244fd8e52841b173c55241a38346083436e8f5c841b0d4401586230cbe15fc4218add1eb61aec42086ec83471b741a880290c1606540198377041a27dc0d18405029a22a45ec82b91d3a058406c420d8c464a3405d8d1b041a3922153c133156608e45ff8bd9021508e620c919e8143427495180a0845342740f28073153e164c14641f39eaa1b4c7a7402b832a00a40b987fb0c1600ac01986dd213a09241088228806707cc0194229955612bc12287ef0f4908361ff8439132d050633383b2805700a40b987fb0c162b6c015403389b200cc5b4402b805205cc3fd860b005642740a0803325461ba427f828d05be1e8c3ba87710fde1b743c941ed993e3d6a0a0c02b028200a40b987fb032a0ee40f680910d7a035e6438d8e81232784672402b805205cc3fd860b0122280410880d7254600ac11440d7812200a40b987fb0dba05040ca83b901ae08e46c78d95195608346c8423983da1af459f8ce88453182c1e241a38b9a15843d08a0c81af141430589f70dba280450a84050a0e05844008b4f059e0b0406b872f0f422f620b0c27b034502460488160841b1c646cb41ed91a23d6a048c6670121058601481730ff602440b08a728347068c0c787cd03e9068e1088ee11246282a0b0c60b0765050601481730ff6261c0f2860b213a05040f981610786068c44984d517b2169c0b987fb0c1601cc14682df0f26109a0d1c02903e60f1c1e1860b213a0ddc3ea81a282c300a40b987fb0c1642740f281f300e60a3416f816102820ae45d384d507ea083437a8b8b03760c8c19281ed0676208a106c2bd0f5e15c43b941f386a207cc306910283db188c5bb819b052208c41944161805205cc3fd814102c23a9a0d1c1a3083a05142a041a3a13a0794039828d05be2d9c6404161805205cc3fd816102830794500893f042200ae770856112461dd2014c02902be00aa085cc6302161eda031cd111b4235d40318da281cb1f8c33186691f3903564df840f041a2c8a066c33f0282051416480da808f03947a6402b8ff600ac0148a93099200641a8804707c623c406680d51fa607b4464859f10521f9467340d581aa0334014802b008e2a4c00c88f107c623242bf8fc3034646d47a58e4713963d120d1cd970d063642066c029003200ac2648351019a3f4c0d181ed9426105c2f289d907b1068e066802b008e00a41a88fd3003223c454983e303463d344f786611e8d068e47883e3022615fc2cf86a51052339c676841b1981044e66d8c971146068c4ad40cd819a03560898028819b00ac0148a9300321e3402388f107c603342bf8753005200643c684c90942413492485ad0a1e177c644914518c62d9a023c02909920d446ec8603209a011c1ee80d51fa631641cf8133026a046c937820081ab00a4549802b0992376430180471192413429f84a109ce006406a86230ede41f438d40d591923d3476180d501cb1b447a440d58afe3f0c7a28f471e92203484a8af2808f00a426484a10a0213ec8268dd90c0600ac549801906a203547e98c590b1e0d3c07287e1019a1e1402340e5a456483206ac02900321e34549802b1bb2180c06687850fc23d04572841e819b3ea43308f58808f167c4148ce280574884014c0290dba00ac0148177008e3d72039c2111f7500ae01486dd02ee011c9454029832a1fec153924100e6033430384d903e614945d290230b2e0e8443f840b157e094435a862b18261c94266922b07b2455c0fb880917e600ac01485bd01aa3d6c72581c301c9035636c815d191a408494e8f6a819b1204039c2a7019a01cc06a82a724820d440668b9521f21fec11c862304523f4c0f642399a8e3e5430e87cb1fa633e2114c0d5054e49040668b950ff6188c2bf859f11b620a48ab8cc71a162d446848797147107b63f2882e83d70bbc0778c54819b0a9c06680d524821fec7b18f5d0aa63d6a066c2a712ba03348b041838022288a066c2a708ba49040ca8c17019a07da0a5cf5f1ec6301c7ae40d5854e49043fd814b0c0e13640f985252046165c1d08abf03d643e430e81ed22ae0f6429c8537099a1bfc1358c4704fe005410181ff040a08bc19c82e501aa046c828843103062ebc33289ee83070e0442c8861200e060c64b823883db102c92083cb0c9e0bfc85e9061028107ae0ca85c9129e1364920898d03d5052e153814b03da01ce2078b2307e2455c40480732402113c11441ed854e052c92087fb032a0dc40f681ea886719947b841ed8bfa07b417f864f24760fba17fc5cf089e2fca0f6c5fd21f2490485e870d080a193c34f85cf089e417c82885b301120bfc2198b050faa07b462f899286e30a9c8ab814b854e0dc43d8840f16460fc451185af06de176405385730266052a1b7c5af19122f6421e836f005203523d8c2a706e249043fd8195182e07dc06681eb8176122c45187e4819b0f2c188898d127e10142678563015a2fcc2de88c5024e0484066803d03d61ec23f2c61713210f0669d86611a81))) (q (ReplayFast.packedGroup 6 0x45c881825f15b60284292835315f244cc2fb841703ea037403b40a1805213348798adb0852141c08b910304be06ec102801701420e2c7a286c91e6234cc7a383fd15f61aec3408d8b12723f4c7144525913e3d0a050d0f322660282283c01700563d041c587ea899b005c015845d89fe0dc41c5c62b15f9005e56d801684530e2c7ad4017805600a411484cd21e6045c88182050376005c22e84cf1a7234ec1d291fc899f10e41fe877f1a5511767a88f5308ba34d200bcf371e663ce45298016899b08a40158029083612be0f981ed074a0a9424dcecb1a6d11762008453874a1a02227c3ff002d08a61bb802b00520794229909d04521174881844f03761fac3bf8d3715f6363a22ec4ff00e60a3436e82de88a7114c20d844f850623bc050441b992a3cd2015c02b1586106a21ec0191e61108668891c11b41106e20d84210bfe1814015801900523cc47a08f4523623d1a210c61d00560064014819515b6106c7988f411a660ff421081611382362a210c0191e8208a45728522883700ac71883c982524a120b0c55102522b6c84e814506ae3f4c36e8b5f14ca0584108841703210ece1d18d9081030fec3ef404b86ae132c88182830e0219142fb402b8056012c0408fcd18f90206025802900563cd40408f431b9a3d8456d86dd01ba34dc7ae8d8f08022be45aa8ce5200649dc5324081805200ac79a8adb1a6e012c36e8f5d08020d5432f86a3029a08a47b08d8f1732392a025c02900563cd47a7804b0be618142ff8f5d1eb60fec331861700ce17bc43a88191492339457c8f431f9e3f4c6c7404b8c3a00ac7a780291e6a2b6c69b804b13821fca025cf4f15b634dc1fe8f4f1e86199c4d9402b8c3a00ac0258fcd17cd012e56d802b0dba00a420d8be6805700ac014804b01ba0ecc040839b17cd020606e86090c0a02021d9c5ff0c0a2be40bb8f3319be3cdc7f381c50cc6406c1188aab1759012e01580dd00560ecc56d8af906a606540258421079110762668d9287932b6c36e808087671b74952822900962b6c040c1c701023d4c2488d3a8103065405d8081095e14fc41c8e48810322cc1e49170809700a40ca8f330dba2b6c6988f39017a40346568ea28057109c02586dd0056455c1d985ff049a3d1c7a2808119c10ece8ab86dd15b608a4532820505c2093621e80498176228a015c04b084e00ac7e689851f9a17fc30486dd032a012410c891b049a01647b68d931eca0fd425486f722122cba126c24d1b2236541d284a90b8e2fa2126cb3f11a1012602483b30802093494d8d908057012c36e802915b642740159103050607867f7841c8057109c02586dd15b6299410281e100560b866998f470a8e3d12015c0290056012417083b39a1e2cfc69c42e1880209341a48d90849b197c59f89791ecd07860258a650422427436e83550052079456e89231dc200ac10182310766440c14190430eea06ec322853f03361c0441184a71102126c05e898509d63ac2025c4270052078436e804b0c1217fc1268833043207fc1188a9f04f6071c433404b8dba00a456d822903ce093408b8283040a0b846998f4707fa198c025819885c34a2c33183fb235206640258d38849b079c1268f4707923d22126c24d1a7616747b286671f69093633191a91ece25e469c41e79e823d447a98d350802071c7da41e1884e078430285ff0cde079c22e8d8a83cf17fc30281e7043209241268f4705c23a92126c6670929079e126844f1e8e46b47b241e1884e1b7456d802903c2440c26781bb15b6079c282cae50a0a05ac6c98afb1a7514167a08d8d1a6a2ea467141e195b600a40f084cf899e113c7a38f651b2634ec2ce91ac889f198c280844f1b15140624a84911a6513b60e38ae5129605ac94444cf9b1a26ac7a941e1a13a2b6c0f28073051a07840e38ae50afe3f2c267816b0f56252a267cf4115023d5a266cd950792363222ecd93089f46a46c8443d8bde02ec6db8cc0884f00a44d14421a2060a0c8218b4f17da01de03b8aaa849b0fec1fe824c883f39ac6908cc51b92359a20eca23021244d420dc2e30b311066491856a882f2fb40fa440585be0f5a1eccca105190f5e84e86e925460a3216fc2df0f460eca1e2c421165d0f0e18e896087733e347c589791a890ece2c68774873f036c06990e109b6178c63a873083c30b7c56e87a30eea282c3b8859b17e1028688181e103ce0a0c0f285ff0c4a2f7c3a084d10dfa0a343d19085245a2e1a019c26b21d900ae2b6902d1d8a2dac22d85bd0b9a0484099842e805300a40b9802b1bb2182c712402b805205cc3fd80a100560d440ca860b006613fc2d08371a03e3d0a050c0a100520cee0b987fa81430284014860b06e20cec1eb40a18c3a00ac05080dd1cd10286050875d073e2be4333857f07663f0c6c78f5b217e33921d9c60b067600a40ca80bd0afe3f0c1d984af0a7e15642b28ffd069e0fd493d43b39ae23aac85f8cca873f00ac7a28d8b15ca35ac106c6dd1e8d02863058029032a00cc015835115ba08347a18f41017a2b6c6998ea50dba02847a34371805639a219dc4cf151d08363058adb012a275c4bf887d0d0e29920d1c27b23e50286656900c805700a40b981230c162b6c014860b03460654019802b0c460ddc11486dd041a07b40f98439067634dc7ae83ff0d762b5c20183a90462) (q (ReplayFast.packedGroup 6 0x44e84e80e50dba02b400b842d03ca262408981ae81cb2f9c0ca816101ca08649188a1103fe170c12d83d91575039607289888373399c3c58e631042347a0dacce11e8a3d1c7a690a11e91039607285ff0c0a02b400b81af0782256c27580bb0916463472741af8afe02ec7e581ae82c3085c16b9116826b1e640c840e597ce427407292a307ae0b7436e83c904022b6c1188205026a43b40c881bb033640dc1708275091504d600b826b05060ca2072c017032a03940b081930436060c4c28135119222ca09ac2231779039684e80170dba05840c88193037604d40dc916101ca06d20dcc13502c2064484386dd002e06e48b082cd01ca03641dc84a70a02108209ac161026a458436e81910326005c0f082cf2101078600b86dd116a099209ac161210e02b400b81b903ca1b740ca8631174a22d409a41b982c2005c1878264836b4204107894482c31b7400b828302c22b6c7a48d331e8e3d34254882082c32b6c14186dd015a005c0b081f5026905860da87fd0afe33b40dc8caa826b10742768f570aea13c2056c32b02c202b47e980050bea17cc1eb92a3048207fc1018ee1062a0c643968733011614b42da40ad82c2005c014819506c602b409a838f0bfe18242f985f10006078417f438f867e03f425a8ca083c30f0c0ef883f051a0e7c10b82f9222d04d61408189215502b630485f3000607840ef846f026a078c07e838f169a177c298803d243e02b209ac5ff0c1217c409a83c3864a0f0a09ac5ff0c1217c441f828d026a0e7a237c1df0c1223840ff8203079226040c380fd071e2d342ef8531015a00f20f0c5ff0c1217c413d828103120f2410091770e3a07821b1cbe702c242741b192a321da06440dd83c90462066c41188610176122c4c48b2f1ac50e2e1c5873a882f41441f88b6b1d162b3a1c5c6cd0dc217647cc8a9886c70a0c13580170dba0ca60248167833220f405d81671ca10b16851825f8652049c08f87a70f75058600b8029032a058436e804b08de097c2ff82c505fe09041c5823b06c62a7a17fc5ff11c207fc101821905ca0c548fd9134858b05840ca8029002e11bc12f85f3000617fc2f886dd00960bfc19b841700fe01ec16290f7024e047c2c784950f2215bc54885df245a1c9a24ac5cf0b5a4af220bc16108de0654014801704be0bfc2ff86dd0096080c162c3370be2105c16282c301b22d342e78529226d105e2f891fb24461d2c5a642ffa38a10b212fc6dd0096421c0c88193213a097c17f9135082e2fb431290b112250bfe84e819105fe10b2237c16117ce09ec140842d953e0f260ff89e904050eae54f8073051a0e7616e820282c305842f9915e87170cfc1728b01226a178c1618bfc86c7085c7e0416182c2005c187d16103e907b606c90e1169905860ca801703da064c10d804b061e45840b0430f832a005c0f681930436012c0c8802904ca0bfe19b82cf059a0b0406c8b4d0b9e14a43c8872e84cb06440dd91d1041f0b745df901a83db005c141827b22c207b42f886050bfe062445a857f1f8607fc10082311fae07820fac6dd116907b68b0828104f60a0c0ca81ed00222f9c0ca80030bea083c14681f505ba063c1018ee1078505864c2816104471254459420f8dba08440c781bb04ca48c428241ed850209ec039828d17ce189416e820104063b84191831d0e5a1ccc093874716e507864de9222836b1b7432f8ce913ea3dc20b0c5ef10320582025c2832206045c3048b7d0095059e72a8a5b1c9d05866558d950ec6362a025cb4f16d20b3c5cf402b9d0a3d7a00bc04b1586005c025802b0c123f341878c7c829307b417f87f90121034687790628097012c068801902523a9400c86a881a3012c00b85ff0c12181401585eb0bda00a420d837103da07cc57c80dd0122035c0e283ab0292126c10c81ff0462083c4118fc310320d8c06841498756286c4808a9a81a328cc7ae404b802e17fc30486050be617c401585eb032a0e2c1ce83a503c2086412481ff04620f24202804b01a216ac0da8fd302ce10ec83881491f89034610c85c3160220cc0b08fd319420a8c4b082230eda00bc06884a2809718142f98f5319c63f4c02544058cba083a1e4c21903fe08c4124839d074a182430285f30bd605dc0f983c901223f4c06b843b20e23f147fc81498292393a1e4c439183907862f684af02520f240f09264873b17fc3048c9f1dba3d6a1c5c0170bfe182430285f3005605dc0148fe708363f8c79981291d460e2c10c81ff1c8a0e7428c842d1b110e761188a5c871700a401580170c12106c0948f330bfe05dc7f186051fce17cc2148a530716337c7e9850b1b110e2e1bb8029032a004c1d481c506e628ec3e68416836b06d467641619bba33a2025d29d1b19005e00b8ac3002e00640948e89002e04a40ca802b0096404c56d8017025200641ab802b0bda065456e816115ca0e2c1e4839d048634e21cec1e121750e2e0ca801706ae2b740b0909d009600a47998f371b120e7435e81bb19be44fc20241e187fa0e9423789b91fd9012e26591030506012c5b480d9004e149a03bc43907f6225200bc07722060a0c00b86dd213a2b6c01481e081431abc7a14077802e1b7484e8355005617ac01484ff083601dc16f814d07ae07b40488db7038a22dc56f82fe80ef13fc6e68370802f00ac0ca8017099a) (ReplayFast.packedGroup 6 0x3f4c10c8027005e3d048fc8ea480cf03b400b80490032012c7a686051e8e19843c188490c123d242ff8f4500ce4124423876710321de46208c3f017e05dc69991c108020d8425388030cfa128c10386370c7614fc37783eb04e61d7a025c07700920d5c00b81951fa6020410c80031602170c017804b05c9020603b804906ae3f4c07685ff0c0a005c0b088b5010217bc8da88191a6a3d4c7e38f5082c301dc02480ed0c0a182400b81950d8e009c0758211030e06241c781b8810336346c980811b2104d62048c3281db01dc08980490032005c03f81351e9a3d2436e80ec826b005c024807f035e0fa40d78135038a05820d7c017009201fc84e807706ae3f4c01486dd10be06bc1a683e308a241f43c2840120e22bec58b8c7f03e231120e2c01708d24a120b0c0170052012403b83571fa6427403f81af026a05842f78879038a35046878d35060e349a0e2c5ef1032005c024807f00ee1ba489581c5122e086c5c2838b032507167e38401100608145c290ba826b012403b8029002e4a8c1ab8fd3213a01fc0d780eb0dd21b745118a65026a06140dcc1e10bde06d4024835d07420e9485d815d132506d64d789b107dd06be00c86dd10be10a48a38ae509da065c7aa8d3524fe3d4c2008b2c82c33dd47aa8d3d04a63aba017c133005d009e1ab8fd30d8e009c85541138432328484e8a771615009e5118281042e062c88b80271cb103ae07f80ea80ff4274879914700fd03ae2eb86b680ff132c141870280ef187400b80770dba078203bc1af0092006400b802902ee065436e80eb00ee3cc466f8f3f1c8a3cec79c86d10ece21843ed807f0bfe3f8c4ed89dd038a42cc47b407f9e761b7479c8f3f0ece21e400c8f3106ae000c03f8f3301e606e42ea8ea281e71b7479c876710f2294c53d407f9e723cec79f8a65040a200c1fa83ef07e201fc29f9091014101de0ca8049035e03ac36e8019002e01dc2ff8113036a07d4072834d188a0e9c0e280f3116e26b203bc195009203ac36e8019002e01dc7a48f4d01db3d1c5328adb040a03b46994077832a012407586dd002e0774072834d02c201dc3c24161802e065402480eb07c603941d386dd069a0d745328adb02ba22fc102845112b205820eec6dd0bde083c0ee8ce906d6338a0eec5ef10322c3456d843903b9083e6db8a6515b633ac6778ce9040a03b465141f597a215fc2f78ce71f9609b20f8c1bb0c4a1ab2075c5e101d5079683e8bd083c3197c21941dd99c63d4c8eb8d34835f065408d804883371b240cb848682c3311420280e482bb0d5c56e411b80320d5c82d40e599d61b4467740498c3a0122050cf3f1e72203479d4049805201240508f34815b3cfc3308f3881430124213404b8bce00841c84049809231f40248195009602b40b080e5014208649188ca1014a170c14640e5815a2be436e801704a212046c7828322062df40dd8f5b078a3d0a056d1ed213a0782050c0a100921b740258af909da3d3a050c0490dba012c57c8017005202b42ff80a0815b012c0ca816100921b7457c801700524a8c53283c9082e2e54118853f0092005c80d81bb22063d7469b84010295012e014804b0432422c0728133142206e408980db01a614d473e404b832a005c36e804b009202b406e811b172a17fc2cf87dd19ca34dc6c78dc91eb5046e36e80ad01ba065400b804b0092005c5ca8a65040a167c3f38f5d19ca34dc7508d8e8227062413d884c815b065400b86dd009602b42ff8049005202865ca85ef10320282025c25100961202056c0490dba005c5ca80490dba044c0d780ad032a17bc40c811b03222d3c16680d9094e2abc1b291a11f420fec7d7411ba13a09ec2164113815a01247a786dd09d902b684e80490dba005c0ca8a23002210b40d7827b172a06447b180ad059a03642538aaf104246847d740ad994a1ff46a34049815a005c0ca8af90092094486d90f30095012605680dd00922be45f380e5843228449188abb03fd037e17280de80930394302804901ca181430480bb1c9e39444bc8d1a81cb2f9c0568af901ba005c36e811301ca079413d8191059a0364253815c81cb005c08981f5015a1b7457c802901ca0a0c08b910320c60d7c8a184a70176046a072c017022607d407280ad0dba037401480bb023612a45518e6f1d0236046b6411b83323f6c14c8e4e822702b406e8029032a29941088113066e09ec122819104060b3406c80d30b2a046c1f88b6b159d044e36e909d079208c408991030376066c7e180490afd044e05686dd15f20654899811281cb02b436e909d15f2005c01481950c56012c072833714aa09ec0c882c1128a0b3406c80d3169a165423584fd12aa1cba0aec1f10afe06643ec8fdb0176107c691836481cb005c84e815d03ea02b457c86dd032a012c2bf8fc301ca06440dd819b04620f22072c26b0dba03920b3c23103f505766e680ac82272d3c135804901cb005c0b340ad802e02b481086d904a2436c87982832116045c881815d16fa350410281bb0802114c7b540ad815a039431086231e950346068913481cb2f9c0728113043248c40dc85f30e0a07fa0dcc2190266027484e8a4515cd044e07286dd002e00a408986090bfe47b40dc8e6903e207720dcc24d017606e2089c0e5213a044c0f0d2a3085907762f7881903b906be84e81e50755))))) (q (q (q (ReplayFast.packedGroup 6 0x804011802680ef27ac019801700ee2b6c30585ff0912378c1878de91bce46a46ef407793d600cc00b8de9043200cc56d860b0bfe29f40ff8231002e378c6f28de71bbe41c42028d57000a32d2017c02f0066005c6f0402f805e00cc00b8dea805f01dc0198017005e1b746f4402f805e02b43118033002e03b46f28d131bbe10040958ac31bdd04ae36886611006202c1028b851bcd03b601780ad0c4600cc00b8de51a2632d46ef8db708021d9c5638def0862159c82840ad8066005c6f581610066005c6f4862313ee0fd45008205100602b40b0840b116200cc00b8def14f2160a056c1610066005c6f489f7140208141fa86230066005c4018de5038a37ba017c017005e00cc6f5402f805e01de00b80331d6900be01980171bc200bc019801700ee378c01980171bca344c6ef835707fa02b46f4821b1fa62e146ab91ad1bcd02b600b80331bbe308c04ac6d106fe04a46f740778066005c6f18033002e379403b838f1bd101de0198017005e1fc46f38d130c460ffc03b84390d7608142018c6702cd00be00b80331bc2005c019802f0c1602b2017c02f002e00cc04a8de1002e00cc0564095812a005c633836b11c502560198017040a086c04a80ed1c1637d465d8d1704ca37fa076c017006618740568df91bf6345458d8e0502523a1a056cde31a2632d42228dde812b086c00b80331bd2025400b80330c3a0d446f18de11a26199c1ff8439029a104c4a54095802e086c10280331bd2005c03bcde31bc2344c2278de68067005c0ca82e10066086456d85c303fe17c403b8b45048a3c3c6184077816e0b84019821915b62c040ca85ff002e0d542e181ff012a009c0398231140223e403b84ad1efa3ebc3208d06812b3f4c1228f0f03bd01de170803315b617fc10c81ff04622c045008195004e01cc03b8ce51e861f047ad407781220dc420d8f5b074e1d6a013c33f188e009a039c6c715862af2011ca231602086462382f90316008c822403385c2065401980730c0a086c0ff820100ee08ec5a282bb1ade2f3c38440738066006470c80b700e501de0ff8201062e091412c818e80e70b84019801906aa005c03b85ff00e602b40da8095002e34dc79a8f5d0c9a187406340958bfe00641a0809480ef0b8401980770032187400b8d371e6a3d7432680c7129a13fc0a48e2301ad01de019801905c20ddc30589f7140211741fa82051eb60d247ae4033816e187401980771ebd02b656e84fe80ef0b8400b83c3037100ce36e80ed00ee00cc25985ff05c20d540a684ff1a6e031c7ae403389660b840ae80ad07c600cc7a38f4d104234ca019c2e102ba02b41f184b300663c6c259801710422362019c3b91a7635046db82410066328a03bc0ed00ee0b8479a8f5d13ee280420583f5040a22c4095407785c20eac1708077015b05742b381c50d7e2dac5d0816d24e2127a03bc2e102ba0f8c03b81af015a17bc2b48393076e2dac5f5842e80ef28544fb8a0107ea0e7c1028327100601da076c0ed1eb60b8409f86dd158612cc69c8f65188a20847b5413f85c204fc0b08f36827f0b8479b8f6513ee28040e283f5040a200c7b540ed81da052c07682e11e6a27dc500816108160fd410288b11eba04ae4018f63016a29e475440ed85c20f140958d33041a100432f821101da3d32095c4b305c2005c0ca88cd23ca0e9440c852f08620fcc1f79051027e153c09590510c0a086c0ff8201077a2f3c11d8a0e878b0b8400b86dd15860f0c0d789f714020fd410280b506be0d2475643c390be0f062b4839307e6476403e8a2282973d0c25982e1074a14bc21890510a7e0fbc1fa801705fa3b1436e814a82570fd42598359085e307c23d847f13aa25dc1dc812b00823acc4018eac877334ec3b38d40876f218405a8ea30ad20fcc2a6849e87573cc44fb8a01038a05841fa82051e9a200c7a3439f8ad2476c24f42e185c2019a1c7c60b043645ec633836b94aa2594144422b825208aa170d29505c204a403f42e1803233fc17080170905071630581c486c71b446f7435f8d8e49d21a0c6a7076e2682195ceb51bc90c061809022865315a415587f518a50c9e05a8eac860312ec36389bf081e1a3c5ac8301013e1a82187cc9d1bc90c1e05b8d8e85ff149c011805485c3005c36888d8859b005c6684299816e3d8213ac3ff1d0509ce00b8b6084db0964122426587fa10e444a42538f1e460a0f8c6db03e1093624a917884831b443bc86611711088e2a4877c842312cc36887c4841f1a4420383ac840f02e46e141f5929238c20f8c6cf09c507765e3844909c9045611380b3022907165e18739064e172a0dcc0b51d5d06be05a8ea2830f005c5454161881a27da089c0171af503ce00c806681db02dc5618f428103006452c407f802e0dfa03bc0b51d65019e00b8a58809343448eb402f816e005c75a402786820bdc7e040178c3a005c024804b0052009c023802e8097182403f40479e7e1b4479d402f804e012400c80291e6200a40178027002e1814056807700920d5c7e98d891c8a46d479986c71b7d00be03b8113002e00a40138f3f009200bc799807f01e63cea017c029004e01dc024915710be3a32013c0770092006400b80ed0c1218142ff8027069a31140238357074a3f4c94e907c804f03b43028077009200641ab8017032a012c7a68f4700ce) (q (ReplayFast.packedGroup 6 0x3d62055c667015601ac006838b02e63e4400c80bb1f4502ae0358669001a3d0400c89b480d7003403586691c9101ae1c58173215a0036019838b02e6036c2f4918500d636dc006866507b1003600680db00e602ac01480bb06923792055c033071617a48c2806b1b6e05cc0e3406b8cca0e2c00681731e9900360398405032a0b840198013001a0514055838b02e600643328413046a068410281ff062e09b4122825d083a01ac692441d81760e2c0b98f6288270e2c0b98d98880b10141c5426d862e09b2042cc19040500361c580730066004c0068a1d089a0aec0a280850d5610161018201046208140d0438b802e25a433381e1802e3b9a06dc0171fca02cc06d80b71c95036e00c817300e633fc06d8349046d036e00c8173006617a411b81e101b50e1e11f81fe864f2b6c46540db806617a400b918501b507866db81c78cca3cfa0d0c0330bd22b82045c07304fa232a042c085150a022a0a2d26300e5036e332841280d700cc2f4918500660704232808f00d61a6c4b140bd8c0a1012039c1c703c20ee403980da815f10bc1db4073817a01cc46581e104aa073c19f91290066004c10c8b0111be062c13d80af18dd036e03988cb03c2071c12a81cf067e2b0c0d085d90bbe0514193838704f6440c26d80da870f071c21181e0864f177c2e8922b13ed06860f081c700e6232c12a8337158606841f790510aaa10bc30583268343071c1aa800300e6232c1c3860b017a07840e3800f03410e1e0e38073119607841b4cac304aa0cdc193cae905f906866b48d86817b01cc46581e1038e095419b803300261fa411f800b15b62aac0d08c0d1fe501ce0e3832703c101b6614806c806700cc05e40459a9a00646a8403380e601140198017070d01ce02288cb06d2086c3028af100e50da60228033116906c60e8925f0ef6064413782bf047e06c213ed129043618140ff820115d60d1c8b981cf031a09f41c543478c0a086c37c8a98808b0d1c019841d06d201140198cda883b0d1c36e8426868f005c05e434199e200a465b430b96ae48ac1884143988e0a1205ec0330cca0c2c0a18e77017a0d1a185c0b9068d050e1a380b90cca00cc20e81431cbe0064019834915e9050e33280331992199420e88cb028600cc57a80791a49050e213834702861994465841d182e1fec01f830b0cca00cc8b18346861700640868355006603ac57a8e67134e39ec5f28341176e489c8398e611726384c1854427868e232c019866514d50d1e332841d084e10b40198346885b00cc7b1442780662bda20ec033046d050e019823722ae050a209c1231df5050e019866519dd01ce7478033883a232c20e8255039e44fc20e807304aa0cfc5618143084e10b492f80332546104c526442d8cbe341a0a1c41d04aa073c522821924be062c13d8142884f01cc1dc8be684ab44a412a441d80e6014c20e832780a62b0c4ab832688472b0c17e4421958629fa029c01700a5107603986dd15861dac5f08a7e8777454c3df84de80e7107403983ba84ab0b645544073883a01cc12a8421039e44fc59b4421883a01cc12a912905b210845c58b36884344a420fc23d12ca0a3216cc2d90dcd095692f877b15b609ba039c41d083e44a43f4823f04aa07fc10d8073166e23d40968a4c883f10741ddc0170dba0eea20ec41d0cce232c780441d82e6107457c8cd6883b048c77c43bb8cbe0eea20bc4e1082d106607e886c882f143452884ef1281104e144915704dd10160e6822511a9100e3028ac087ff33dc0148cbe87b3371c0148e5e878b376c0598e3a8787226c78b43b99d8a0b8c555920b23cd0eae45788a1098a0eac1a743b787e22c241f743ab9cc245e21cfcc5107e10e46308861b1e310e3e456822112360e44918899e805b18ac1a9802c86d72664265872324290d263198b530e722f0c39f8c2c868326640d386c701d62f4a195c61b219d01e6394841515a2209c5fd809b00f10c9e32f8f22861f17a41c98b6d07e50b8650e8bfa859b22bc25e927884e71ddc6ac42658b3e409c3e28aaf07ea0e8422b4259a0423d0a106c6d11c0107c62458f5a83c707041d3896d10ca20441fa87d908da015a0efcc8d1b1d071666080b91995061e099856908a905b669e8d370ec6328a0b3c673202d058609982ab16bd0576037809f249604820a6c0170245052e5e18a58829300a44e1413f994e00a452c412b8c4a281a079c2f9196103b639b854f21b9019e27181f10845005e00b806680ff33b436a8cee80ef0fbc1f8854f0d1d005e00b86c700fd00be51a8f68804f02d482740178dba0b34013801701da00bc6ef807701e6378203bc0171a2637a43318623025637b403b8de50dae124203bc3fb0872435c03b8c228257188c00b8d131bd2198c0958de50b761242095c0171bd2344c095815d1bcd04ae1fd8663074a3ed48c68fed09ce125c29f84a51bc903b600b808101d9044e18e8c2e81db03b4013d2a7004d03b608982cd0dba02dc0598e4f005e09cc3118a5301da3cd421c8c2314f62b1c267869910e23394060900321be2e12076c02f04e6188c0c38439110a21cc0b586991f9627b2056c6231e6e3cf466f88fb0dbd01de537869880e7085c20c403383c628b2017c0671786009e00b80810066005c0178de100ee08641008195004601cc01980170655008e56d85ff0432) (ReplayFast.packedGroup 6 0x2b2024c00d00910e26006880a842300341084383801a45221adc00d11fd090e0068242867700343ab4333801a292a198c00d0ff90c9600691b486430034198431f801a2c1a18ec00d18ad0c0e0068b9685e300343ef42e9801a3b62167c00d09210ade006888a855300347f64289801a21ea142c00d155d09e6006919684df003451f4031801a00c2136c00d2471097e0068bc084af003456a41db801a3ed20ccc00d05d104ee00687c4827300344354127801a167a092c00d0f05047e0068198822700347e44103801a406a079c00d101d038600683e681b700341f040d9801a19f2069c00d0cfd029644c80a51e4903160068b0c814b1b1c71f8e9e813700345e840978e8218943988321210901660008fd2807700040014039824a130408f40018be62b6c0004035888610fc78a4001806e0d5c112800106a20d4c01c8337068a29fc02c8097243e318c13782c70596091401a803b014e230c29885d307a1025e50c83c480b3089420c403986ae089401b8a7f001a031401b8357044a00041a8809b051a02946368213246207fc02c823b04da0fd46c28039012e07541d0843f114d031611280f30fa5026e1ab8225006e026c16e820304620bc418e83231b0a047c87b81270276286429f809706963c9c3598f288137026c01b8357044a38dc53f839b11d5026e01b8357044a0d4c062826f01360a2471b81130a1a13bc49480d301c22412069c357044a0d441a985f3020603f43c48416818b0bc467e8a08812f0d5c1aa85a8809f00343118096809b0034311901a806f089400085f5006e0cdc1a2833f009e044c06d813903b6036415f82c30582034c01a803b014e013439580c5048a095a062ca030bae2cac1ab835106aa15dc5018bab021a487c2bd813b184a0adc483891d12820314481425781b6080c39481ff05ca0c0c090404d800200dc027811301b20b0c160803b074200d40538139057e0a441a980db067e0d5c2f985f509ce31d4553852b07f2013432a90330462230a06cc35302720d5c00085f50e62266c63a90af0206438455382c701b229620edc037009e04e406d83370bea429c01b82c3057e0d542fa8257243e0c940ed425786ae23aa069c5f50f8d01361a8835307a21fec1ab83550c9231d48be8257243e034c75b804d0665095e1ab835106a631dc7df866d0396249449089270dca1d647cf413980020d441a982cf05a21d2c3a491be82270d5c1a985f501360a24398899b0a1244e413c409b859e0b4446b404f86ae08941a9850d0552013c04d804f06ae392c1a98989071204e2027ce5301760d5c7b0403786ae00dc9498357006e013c11282a906a6143404d8113131204e61a883551c9239141ad8e5482270d5c725409b86ae0d4c14d85171251020e1ab83530c85013e1ab82a6806f1fec12b811306ae089400083530bea05cc01b809b1fee020c0ac82a312aa24ca01bc00d02e6095c1ab822506aa17d409c82910e3a0a8c8fa8321066a0c5418f813b0266049c2b782850ba2173c2d681070e5600dc027913b04be06ec0f78741090218743af425f86ae0d4426e817300020d4c2f9803b237e1d04325866d0d260cec47582b6827305cc12b811306ae0d4c2fa90a304be04e467e828c86970d5c1aa85f5069504e61ab83550bea04e408f812105ee016c2c5834b8ade280c2d6873284bf0d5c1a985f5214605cc12b811306aa0b7412f433b923a24dc4a389430cea216a01bc00106a20d4c01b8c790ca21472192c3571a39095e1aa83570bea095a089c35706aa17d408982579a3a076a089c2f1044a1f4c08982250002080448d826d0729044e1ab83530bea095c0fc828d063a0c8c192811285e32a7c079c21d01e60802089c1130e660bc40934333924224340bc891885c30034311833285130b0c16088d684df0b2416388d6844b17cc2fa8ac111950796006801b0c12035c2ff860b011636cc6cd8db11b3a32bc30a892b0bde36dc6d241d18bbe1d3c3ce41118c161c82045cbef0116365411b801a8117006c30286db044a0ddc5f78111000e0744201808b15e2263c4b3862d166609bc5c88289094203fc5ee411197de089408891531b1a4acc4e1411185c232ac1128bef1b12003408886db03c90c3e00685ee85c3186c112ce751b15063e40381250abe306205ec60520ce089405e818e85b300348694149801a15fa085c10b022200646c58cab1b1224ac11b907c821730440a482d90216270a16cc14907ba19ac4e1829396c6132409b92168293006c0a48d8482171324085425d801a0d2a11bc1110096270a0e3c1d30436063a0dfc1bf052643a20d0c60b148a421c6ec828882db18540a2c00d0e79036e00b833a811707440c8400d8cce0032039ce3901723a5a035c16d1a610036035800d01b601cc465821b0c0a29540459129083e2e2a045c8cb225201ac00682d9046d0036039800d0116232c055c3b904aa1814019d06706fd0036055800d00e621b401992411df902ae006839900e501ae0068177119638dc03580ab028a05dc465800d1dfa00ce0068033017202ec74a8f03061e006477f414582ee232c06dc00d1e0102ae0bb88cb001a01cc9208f0080d705dc465886d001b036c006806b0052199c6f1406b828a19a4055806b001a3ccc0068033071617a41d3918510c231ec1c18f4e828b00341c581730cce))) (q (ReplayFast.packedGroup 6 0x43dc2c48c2a812701f406e8055007201c410982f30a7604cc1718ab3141243dc1648101126a1edc0b9803f072101f606e8055007201c4109853b04ca008408680bf00fa1d5455582e31412222487b82c90202156403d8b730772000c36d85f50e62024c15384ee812724b448f82d5125101f6038821d0426006c010813300fa129c3db854105920216627828d05ba222203ec07d01ba015401c807104260bcc11082050a76099400d802102660214627854116e616242b785d10b621094397805704a2020c093902709ea0a140be8cdd09163c8468281e31f25021603e80dd00aa00e4038821305e6087429d8265004204cc444812105ba056c14682c902021edc01f808500ae027c037834f0006135c2408ef70509021628483f50f221cbc128813a807f03740428057007e1f541a7847d02f5021606e809f00de0f4c00185f50be6196203ec0dd00aa00e4038821305e6088410e853b003604cc04283f500ae027c03e80831112048416e806f051a000c08085f50be60f4c32c40838a76008462783d304d205ea03ec133010a0fd402b809f0042037401c853b04ca006c0418c4f0a822dcc5d5807c810700e402a8c3900e2084c179821d0a760994099888902420b740ad806f051a000c3c88101215e242c48789110e5e1c2c041408581ba015401c807104260bcc10e853b04ca008409980851112048416e815b051a0b2408087b701260f4c1a7859100ae01bc00185f50be6242432c8c388127056c284809f00ae1f5423e817b0f2201f6397807c810b006c0108133010a313c2a0408580e208741108aed00aa00e410982f30a76099400d80210266043405f80cf0a6a162424e856f0ba216cc21283d3149e05ec61c8a251392291c5148a4313c60bb42c3815280e314ec02a803904ca006c01081332462284412480db07ea00fc2128729115a432418b8abb04b60a3406e807100ea0bcc1648101000604843db82db0bea17cc1a584a70cb20944220813b00fb3bf40568f3080ab006c099821913d6284406d803b084a00fe2eb85910a8100e609988cb20da44a410c803b11bd006e099803900362224090905106321ef200dc0390ac6006c08e8084803743dc16e8c690aae00e45448a23004200fc0ff82050432084c3fd801b051a0154008920113a22244127810118c6487c268846b04d6120430780f280ab43dc16e8c69007e07fc109828d055e00e410c801b0ff62a243948aed040a0b4c2b185570a7e288c0108133017e004c57c898101fa09ac21a82cb04fe318c24084a7093a01541f78057014e0dbc1a7851300fa029477e81811026401c824811f01263c8c1f58f2881270dec4c4407d8902028486a818110aa119c40a90071092047c31186210c2e0ec41d780930de226ec42589b71f2e31c46398e650b0a13a4415405580a2039c01e403fa1ee0b741698c690ac614fc01c8a8906aa0084099803f021a02fc0fc92311422096c1fa840f082a2ab455d828d106a004c57c805d01fe2604157827f19420994631826b059612043fd84a700aa01f4050cf310c46028203ec4811d7604ec429862310923d0c7a38f4d14b63d2202ac513014a3bf475d90d5027625cc429824b10921bcc3788635039220b40ab811901f223a407d812f02d21c3c4ca40399512288c010813322ae480401c824f02ea43dc03e807103f2015203ec0b103fd00860998527004215a40c38039824201f482840218342222409985270072131425f802102ba015c05e815b069e11f40ac807b00fa006415587d5001613241718791020a33642308eff074e3bf2082c021017a04cc2938039098a12fc0ae80550342222426484cb00ae056c10c82e3069e11f400c82ab0faa0fd410284a70c3a0584023899d21aa0d9413588571032487c0828c29230a14ec0bd8ce68343149c01080bd02eb01ec355820282c3049c813801906ae04ec0b081231de905864b68518823719e477f40bd8266149c01c84c5097e00840ae805700aa43dc090847303f20222010c039099612fc2628527003204cc14780bd023606843fd822d040a05d402b8021014e487c1a7826b0abe45e41f1816082eb00e408d84c5099208b40288175044210942e882ff0f72080a0bac4cb097e04cc87b812105ee157c19782131302033c0ba42ff85fe07e487b42ff983217441108424845b00e425f84c5003204cc06d834f0abe45e458184a48343046c01c84c50266086450880db05fe41ba08dc0bd023505860c090070656047a08bc61d0721042610989de817b0d5c00d805d021202f41168339220104261ab805d003600e425f84c5099204cc3e4834f0432036e918847f142100e608b81610036149c08b8161007204cc631899916be069c010805707ea451408487b7059203c42d680190a1e2d0401d826b040a14fc27387fb0342187457281811022205c7e58879070a036c7a041a180323c046c2839106b63bfa08bc7b7026608648228117050227ac50881a12336310a1dcc7b709a6487a1ccc133246200ec03788df20be0ce47fd43958bae173c1c5c56f23710986099805704c2284215fc133111243dc2d9856f0bae16242c58c6300ae00842a041618f6e318c164835700060584630907705ea333a01dd231004200ea01ccc6102661edc19a82f50071099609991f505460b0c15f921e801b003413240ad801a) (q (ReplayFast.packedGroup 6 0x3c624490c517dd039e4728254807f116424488cb007e41d40788ba50c5a227c0738228807f00fc22c88cb0bfe262412e848a807f232c01f80f9a3923ae201fc355046612244658023064e00cc035835908b200fc12a90670b0503c6056860921b5039e1d2825d092e124c88640e188760cea06ec7e903c9016e1ab805a80430d4c01040db86be120206ac0d50601020e04183c8819f00641a440bf8c360e0a05ec33505bd02c655488ca815f18140e3405d844a0172056cfcd004500de00b8036814f1b543f640a58bd60a22050c6b9063d027e0d59095065902767e181488127053c7a4408b8382424a044d16b023d021600b87fb1b22343c59d8d928107085c34e407d8032391a03dc29b09e615e203ac18503f501ce17a82fa80d7086c1c3808a8067008c1b4806b00be41d40118adb06aa09f401981cf155201d400c8d87090a153c05785df00e62c745c08751034a271c0c281fe80e70d54011807500b600cc0358e8d006a00640e7802315b606c483a8073213a29943d680d080eb09f40118adb00d6017c55a803e8067008c019819080e73a1c1c483ec806701cc13e806b00be008c56d912900ea47346c3853f00f600cc554407b85a607e40d9862d22560cb49434075825a474a039c0232156311c0c6406b9ce227dc50a844b00be1e341bf405b8c1e17da01fcd87182a0fbc789858b0569008e01f80230c1610f403540238c0a01ac561860b00461fa401f805b0c12011c92f807186ee3ce47148a171b1101ae01f860b1759016e01f85ff02ee3f8a01fc02324be18242ff803f1586016c035806f8c36339c622809a80d70fa4038405b8c0a17fc011803f1586098c30486470c16497c00c837300b61aa475f88f31d7a3b043bc8b0e80b700647a2403f807e17fc46885ff055900fe011925f0fd21814304803f06ee0e9402d81e504ba120427f825523e208c484d8f5c80b745c4369825c807f182402d9171007d016e011925f0c2200fc36984a9063a387201fcf43156a008e00b806b00e60f0c03a807300de00fc00b86091e12181430a83a5061e20642e384a91e0e016c0118fc71a5d01d603980170bfe21bc7904073802e17fc71e806b00de00fc00b807300e318541d2830f05e221841be85c6807f005c3048f090da200fc5618f0c80df182c00b8efc80d7005c00c8a7e80b7005c210402380460864855405783ba22ba015c4ff005601ac02b8daf023e3f6c0a48fcb00b63cdc1678f5080b70ddc71487d1146e3cf202bcf351e9e3d6c1fe81da80ab3d147a48d331e963cc47a08e290d9e184c1fe82d8807f1b4c781403b9c623c0201ccae30ca900d658e83e2804b2f942ae402184a245bc240401ba04e049a000c00100b900460108133003600e401f803b09aa00d487b812105c60b742b785d100aa00e401d84d9006a43dc1718133024214fc169803f004a00a400d88cb1e023c2400883f501c221dc3fb8f0707d63c32008c133006a048400d80390076135401090f705c615bc2d885ad0ba2004402d4035807e00e4404801b004204cc1cd82bf05ba1ee42e8803500ab4114305928107ae431a01ac03f0036008401c880907360afc3dc85b90ba20b5c593803b09b2232c1328011006a0a1c1cc921e806b00ec01c8a1107ea00fc26c80290042232c6c2801b10120afc16b848102660d1446f8af913020b2c39788cb1e0200d41958522802300fc3fd80390076136401480211196006c7808d8504ca20241cd82bf05ba0b5c240802502660814109828d149e10fc7838055243e260483282d10b4a004439783f516961104291405584d60b2c0c0872f102e401c43c8b5511063c9c2a18f2e807700e44048c630f6e0b2401d80f1073216dc15c821d18c100ee63187b70592006c010813321ee048417182d705ba313c14682130076150201fc0550036008401c8809007e0afc16b85b7026608e40ad806f17b241146304055807216dc010803f0902006c83680291e0204cc06e81210a7e046a01fc03910122aac171807b21ed00e600d8021026600e4631921f007e0e6c555883315620b8c54f888921ee09fc2ac807509b6015c2ef8424807f00e490f826b18c6006c010813300aa01c4836809f05ae0b7404185d70b22162426b8a1104c204843d68481040a086414682cb007e01f2041c01b0072318c038809f05ba0b5c90f80210266020c9188a1101b60274212828d0e5209fc03a84db189e0482041c01b0072318c038809f05ba0b5c836826500aa487c13580210266081410c821304421f3c14682cb04fe120426d85df0a62313c212812100ae01bc00185f50be61964870844100fb049c813818109e901c602a803918c6006c010813318ba01c411087c9071501c60108039243e04cc02a8c6318ba006c1ca84db0506232c50880db071e109202ac039243e318c00d80210266000402c800300ba1f4c15f82dd00aa0e5426d827f051a084c2ee40558b9a16248dc40398036008401c805500020164001803b01fa0e6c3e98109057d015600d8021026601c4110805507361f248dc856f189e31742a0405580e20874109801b0042024c02a810101090156049807d01ba015401c807104260bcc110853b04ca006c01081330a82027c0fc803f02422dcc2c4856f0ba216bc2d880890e5e020c220403f8266150406e815b007e045a04fc0211112) (ReplayFast.packedGroup 6 0x18b4560800f0002008c6688a5900d23f7c00c8bc31af62a2c1df833b07f627c411b8431011a002c11f80868057000c073803b000e18b4560800f0002008c5b88cd114b201a400c8bc31af62b9419d8a8a801f000400740038002000c007ca590032186c6bd40038076039c0008007000618b4560800f0bed000e001800100463342007c35306a20d5c5988ef706e613840ea8dc1125d000e0008a59003200046bd800106fe2964094835707c6000c0008a590076002c19289c2800f00ec53e800f01ce182c0008023005600e4003810f1c6235ea003c03914fa00ac01d8007001e039c2ff860900020dfc6bd812902da01ba01cc00114b100ae01d8a7d000e003c07386050c121fa43058001004617ac01580d706e207cc20d809108760c842568c82805729f401d80010046039c30587e90c12003c003802b02520dfa015c5eb09021e1402380e520fa03846bd40018076039c0228039039e2004000906d00aa448c0158023156a34d47a98f511e822b941e68f32808b00ec073803900962ba411e909d0002011404180d08097011401c800101ce00ec89480b120c60be4146823d01f1011601d877b01cd00e601580e7007644a4011827b05060a04146906d009600e457c81b70c3e13e418788611c923d5c7a08ae5019500e6073827b007644a4140828d00960a0c01c862d0089012e073803b0c52012c4be403981ce00ac01d906d22520a0413d828d04aa00e202ac6dd01cd00e6011803b047a039c01c8185246a00d201cc03b047a008c01c81fc809700ec11e80e7030a06cc18a80b0807323b401a400181ce00ec8948000806b3d045728f5919c63d441368f568057039c01d9129005600060008219002241b446f813d006a09ec12a90aa806b039c10c803b0316170c0e6402b807641b401d80e700aa00ac30488e5225d00ae01d80e72252015402e80a9156a1b7401c9123006a008c031804b0d922fbc8918aa10326081427f802b0666262402d402b9542065c27f802a809700d401c805500c6039c01d8ab50dba01748918bef01ce182c27f803b225202a401182630096065c015c30f10322b94015808e80c7039c03a860b00c501d601d862d01ce2ad436e912900464274574829f047a0b7405e82c480c700ec31680e7156a448c8948063042e0a7c8fd81ec80c7039c01d818b039e467202dcd471f2a48f47c94055806a39c201cc03b20da039c141803504f600ec12a848122520a04146823d156a00e4011808315ca20dc8ee85451d6500e6073827b05020a0c01a803b01ce44a4146823d00aa02bc4be8bf5054200e202ac60f008a012e1ed80bb0a05011601d80e722520a3411e82a112c206cc18d8074806b00ec0739129006a068c293803b006a039c57485f10c16182400380550bfe1b741ab82332252008c022801906e6018c02d8aa0808b039c01d8527000e00d457480550bfe182c2f886dd06ae08cc00c91290046012c0228255067e073c0668689226a062c25f82c3036607e4031871e808b039c01d8527000e00d457480550bfe182430586dd06ae08cc89480230089015626289e70b1e3162025c0e7007600d457485ff0c12182c29386dd000e0d5c1199129004604a409b804580320dcc2f8806301e2016c02a40358a4e00ec0738357046644a400380a90dba00640118335066e08f412a804b01f200d4891819101a206a4149813706e6018c364805b154203c4022405b849a0d3c25f914509f6237429e404580323d1c00c8197021610fc0474035807608f41ce803b047a07fc073818501ce149c01d8007066a0cdc11e80f904aa012c36e83570466080c01a83150366016c316815f008903e604181ff03120342022ce31008903c6718907d008e03840724063885202a41b9819a808b006402583e3008a10fc031408f885203c407c82e704ea023c4bd40f99a92352a022c11310ea0064244852304ea34a43b4804481e310a459482751a960fec6a140e7919600ea01cc0390bfe074c314847121e2074452740398bfe00e457190f10f39037621c861b0a450366169867080771b2c00c803b1dfd034e137830913c900ee0118f0100763c244b8886c807700ec0118f01122a395c2638f0c8077034c01d86d11e1a04a40118f011dfa3a54959917e8077008c01d40d386ae008c78084391c62090c3678f0515ba3c2a056c213026a39845db403f80322edc5f18998804700fc0118f03007e008c3638e95007e008c48a40ab897a1c0429684a080e3101c36183b516d5012602483f080af08045db8049179e083a024c3ef03fe1a5410040338a9e17c42ef88a100ad008e4658023015609f2011c023119600cc83a80488067232c5d2862d0066094407384fe806718b45618033218a4162024c0711196008c19381b1225202b402d8033218a2b0c0da80a910be08dc3238d95023e22ec6c880491b4234446cf8da30ef2034c4c580d880932ed408f8831024a21244558d0d195235fc02486bb075235cc31f81bb022100ce465805f10be00ca056c8cb004602b48e48a58815b232c01990c5176501c65ce8023956a232c05686090046043406d86c70c0a497c30585ff01ba3d0c30d807104ba0cc468240719ef63df44d28cf2807f255c465817708b200fc07885ff0c0a182c64587e924be3cc40388fe28073073c314803881e3232c07880f90065)))) (q (q (ReplayFast.packedGroup 6 0x2f540938c291fb60c3c02a8051001e014c1aa820503fe080485583b30a3208c411d85fb06ba01340da83a1037605ec3a68073094e2fac26e836507ea01da02ac051001e000400b81230c46014c1aa800b00aa016c08f8149200e3f0c5ea806100ba01a4037851900d60cf402c8ce880df02d41058eac80d734c46a0867b1a7501a67b68ceb0416018e02c8d3c80bb188c08f900700b901860058001002e048c0298195077a081402ed0c10371016e028800f0002005c091862300a6065402383e3090227345db8625218603942a7855b1d8e077401988af000a305c1de8b75155a12aa02ac0010c46014c02a8047134e311202ac00100a6049c6148f671ed63cdc33d8f6480a31b1c0078001002e048c311805306aa002c0208045029e012e05b8f5f1eba3d8c33d8f34808b00043118043024e02dc6148f5a808700040298463134e07c2020c00100a6002c14c80b71ec63244725402b8002065448d805116260fba011c00100a6116c67a400f8296000400b81230016003c94a80010c46000402980b501b6047c8038fd91fbd003e00080170516014c323800b0246188c0118271016a036c08f81130292049c80390491f8630a40c08bd5040a003c7ef82010ef2090409c80c1081e102c90289ce80473ae400580b51ebe1b1c757400f9a823dac1898cee80173ae46f28007800e002c020802b00320d5c0078001002e37540b98045004637f470090111c0637e45f280251bfe129c1fd8fd110a221d42be82728047001c6f6800f0082379c6f580010016005c6ea80451bc610e40b985fb24b22f942ae84e7094e1c6c26183de800f008c0058007003200040218df11be610e46498dba808700646f080010c3a002c011804b0daa3244689800b0056010c000404b8daa46f46f14023801600ac0038001002e37540b98cbf1bee38440008173003238140118d5f00b207d468c4023800200647028b991b8d002e00080171baa05cc005804b1bdd002e020800b176e15a4011856906ae053c2e28dc480172edc2b4800f0015012e5db8001008a1874244800f0a7e012c00086d5061e0d740899049013e1d94218837907de2cf431c83f5052a1ed409d404b80323782020c0191bc20104022c0071bbd010e30e80171baa05cc6598dc71b7a016430c8d528083000430e809502923f0c0158cb50082378c4b5871b1a2601646ab8db901de1ea2020c041005632d436d800706520dfa020c0010c3a005c6ea8095001e379c0b98def1a2600d46f48be51bda32446dc4035823e401c1058401018e06043758198800b1a3c00280a28057000430e80171baa05cc0158363007500ae00c8de100560004003861d0136377a015c001002e37540b98def003237840038ddf0daa000400380171baa003c0b983a71c5637ac6f38ded0bf62c7c012400780562f0c00080190c3a0d5c00b8dd5006a01040098fd306220fd40228043079618942fe8311000205cc022898d0b222f94215847d0cae07a43298749057a2f0c00c8017032a001c025849d00aa0cd416e8a61045e063c0fd405585463eda025c761028e059452f4007803205cc00b8006808b489c185404382e6089c0898875100a010c4e280dd1ab5010e2be8e111c1e27e46fc40418002005c6ea861d006a01042fe81731786430c113404182923f0c08f900706b200040b9804117aa0ffa020c5fd06b205247e18125108a047c80380190002430c5ea8cbd068201ec65940359786000430e800f002e37540b98e171c2a1b4408f8149200e3f0c01a8bff17aa32e201ac001002e37540078bc31c2a006430e81731c2e1b446fe80351ab900ae5e180010032187400780171baa05cc020805f0056385c6fe8e150da200d61928e0910be0dfa015c0411786000400b8dd502e61a5c00c861d001e010c188898d062600ac1fa84a7008a10fc01a820d0a4501167068e0b0da2200c120817912a5010e000804100be202400c915c8083355c00080171baa003c00c81731bce17f41ab8bff01aa01041398cbf1966324405c8cbd00c235f2020cbff1786000400b8dd502e6187401d822700c20dfa01dc0010073047c3c08148806b17f45e1857d064a21cc113862505d100ae11a8019002e385c7028dc70bfa2d5c473831308862e64467834f1c22388490182b715061b02011c2071ba1003e0078001002e37540b98def0db21b446f28deb00322f0c6f08ddf178a269c6f1400f8002005c6ea86171852049a005c54b1b9d001e17e8e87018602d46f58de3044637ba001ce511c92395472382231c4d000600380010076039c89480230006003c0058045015e01ac10d89eb068e017c0158af10f0e234c054862f15fe00e45e18043006a3d446738f451a72276c152403586e6065c7148a7113a625d401a8243008234ca021c3731e6e3ccc7988d311c52010c12b40458002296400380e700562b6c01d86290c5e000c0118bc3008a3cdc79c8f331e62294c56b81b11c51011601d802b0c52000c0738bc3000e2b6c317800f004601140f38a050f5627f2022c03b0056039c0038adb0c5e012c0228d3b03ea3d1a025c00b0002008c6f1822b03ad011600180e71786001c56d803b0c5218bc2fa800b001e0004529804502520fb48e38e86808b38d41df88a5238e0e8c11b402b800600040738b8114b1002e02a802b0376000c073803b000e) (q (ReplayFast.packedGroup 6 0x3d6c6728d3700a200dc02c8f5f029e00aa02aca5900022a2c005800f006605cc02a803d0166417202aca8b001e00040fa8357001610e45158bc502e60e8c006805500fe1b6c02c806880af10e4000861d02e600c47188ce500be00aa02ac001087228ac30e817307c600c40288f75009218646ca405180021874187886107020e84093902704e212cc00d827915de081439a81bb03fe05ec11880a0801b000421c8a8b0016003c51583570c3a00cc0b9803d029e2f940fa804900d6003402c8cee801b12cc368867b001a33a2024c06319d500f61ab800102e600240058017032e2b9401e8d8d1b32362c5e28d91029e2f943238c050516365432d8d92807b0d5c000861d02e600f47ac8f41008b01047a890c3029e402433d8f54808301b4000403d800208d430e8173007a3d340208f45038630a4052889680830d5c0258be502d63d1a01ec00106ae18740b98bc5064a0efc0598e4d029e2f941a640338002003c0b9800900322be40198021103a00e423181f1117a23043d9403395f2006400780011d7218740a481271f86409c5ea8ce4801f000400b8dd48013000400b8dd500120004005800f007a1874019804500822272022c0010012002c007803d0c3a00cc0298017032a0114300848f176e1b1c318855b01da1d3425e80ab0df612846238143058e14ac855868502f501160048001001e065403c83c10012033c000800b001e00f430e805300660f8c028820503fe012411883f5008a0002028c01b00ba3d22022c04500a219dc14d8c8480a304ec0a484b31f8601444a8881e80a302d476a4045813a067a00dc01b218100ce004800f0002014c01980cf16de18cc5a9840d088e3b1c028838d00922b4c1d686c5043e011439b855705f901162068b6f078e1d1c1b685db16ba094c397403380160024007803d00664a7c0228bb70ab603b42ef82cc808b011444e403380160024007800100a600cc2fc90c30c4a120402a8e19061e2064138864d04f2009c39a81bb02de0e843cf81d4806700f400080530066120401e8033023e01147a48f450c7a3cc2019c00100a61b1c5db855b1d8e03b42ef84fb006622bc29980570e5e081410f82910f1e0b941018ad9046231141708f4480a3180c206922506e900f600080530032008415d853f000206547118d6f0882006414c8127204e015405b801900023d6c19681c301b1003e0408051001e0004029800b016a02dc015885f09723ac43888eb280573d8c7b087111b1d003e000861d001200f42fc800f0002014c03883b707ea18940158481186a002c028814900aa016c10882e91b11016e1748d94807b0004029800f0056002461a800b008a0142015c001032a305c004805310be2edc2ad8be5077a2e4c763821500460cdc3c789610056177c27d88af0a661cba015cbb70ab6384c93c83ef08ee206a011c001032a305c02980de801f00040ca8c17001201e400b8601253e016c1008203042a091419b90cd064607bc403800f176e156c05582cd1c260fbc23c84750079003e004800100a6003c01183b70b9e00aa02dc00906aa2ae4307929f0c0200040ca8c1700a6002c02d85d90bbe101c1f7843108f211d423b8693040a0854030800f05ba0a3403783bb016e387a037c74509ba1c04135800100a603cc022825880c34a7c0008195182e014c00b885f05ca0cdc0f7803c80b7231c00483b7082210341aa8ab90c0200040ca80530056173c3a18ec700460b740308345048a07fc3468b5b2236016a030c001002e06540a182a3242a016e63b872e80570024208840d0c02000400b8e1309ba00ac3468b5b02861c0a015c001032a002403c8053077a00ac2b191d8807b00040ca8107007a060a015c5bd02c5003e2ec8407073d0026007802b0012014644e885f1d0d012e7a68e350da2024a004c001002e00ac3fd8053032a00640259015001200b40288126805b006424081df04a207c43d98235005a4a8423140098032000400b87fb00a6016c0ef825103e21ecc45e82350c56289c004885c80b7000400b87fb024e0064000805198520d0a025c00b000200ac025861d0002005c3fd80530072047c80381491f862f54089880506aa053c00c829900aa014411a830680a300044a888250862014202ac00100a63a42028cb351981012e00086270016187447e8001002e1fec00c8053009500e600c92a5090100ae00780010016005c6ea800100a600ac00c8d6f1c460aec128861d0a7e047c0a490071f862f548ab800100a633b40458ce919de339c0ec8231014d00ae000802b0072004c0e08001032a045c0298f471e8a3d3461480271172049c7a48c9904b22f0c714402b805600e68ab8ce0805700040298355038218747a680271e92053c71a8038804f1b44044400f80560154028800f0016000400b812300a60d5402d8061029e009a034cd410daa300a030c0b51d55016e00089a7035d01360008053002e06540fb402b80aa014400080170246188c1bb8053032a047c09390071852013460b83bd040a0604015826b07da17ec17e800100a6005c5ba80ab176e156c55686a0809b000400b81230c46047c803800b024e30a47ed805500a2003c026818104d602d47518eab05fa17ec02d405f80b234da02dc00100a602ac03b83f5157e438c1b2404d80be000400b81230c46047c80381491f86) (ReplayFast.packedGroup 6 0x400d80150012001421c8e45145607d466080591a350066001800d802a3942001c001000a0f7400680090db600540b980190005003600680110012009400a800102e600140078e551a361b448de400d804a0d640064025801200540008173004a1b4472a4025804a002400d801500020014007811f200e39146dc8aef038607047268cc10bfa2ffc0a08d62804b00040148023802a391200dc07d002b00940008017000a0f74007801501720e5c08f90070046006c004817300323d34013817d03863d145f291f71e8e3d240e58b1b0065009e0008025001e0054004820502f22a5408140258002003c00a811f200e0494424802300361c1c0048173003206fc0bf8181038606f401282971e9a310461f8f4517ca47dc7a38f4904121de412080990dde147c8474025801e005408f9007001200040bf81c1004605cc00c83571e9a31543898d8a8047005471880048037000400a800507ba003c00b80b901660e5c0038029003646f4000800902e6006400380111a8234cc6488d3e80370004002800902e6006479e8f311e7e0a6c3cd4015800200240b9800507ba00641ab8023004e00d400a85fb005e132c7e98025255a38d403f801103ea070459c8d3e802b00d400c8015003635ec020800880370c1400ac035004e008c00283dd0002005c00c8357034e3f4c29f80151e8a339c1d382a9017200ac69c4015804e069c29f802306ae3f4c01a801b000a006471482a9002a3e1c00283dd0002005c0228d3a802b001401381a70a7e00d400d801900460d5c7e98e29055200040048173091e010471a8d3306d61ca413f8014806b006400d8f31004e008c000800906ae00d479b803713323f4c2738cdf11ee21846bb403780360d9a01ac01b000200240b98a2f23ee009e000800902e6006c0238023000a009c01a834d07f600647a48005001e10e40fa8ac7009100d600c80271e920004004817307c6006c0238be500823112013c001001205cc1f1801b008e00643688f4d004e3dc45f280411ed5009e000800902e61b4400d8047004600141ab80b3216a37bc89590271fa6004467789311a81008e00d8001001205cc002800f0032009c36d86d1008e0f8c83e8f4d077e10ec0118f70804f009c01a8001001205cc82c801b1b1200dc6c98005216a30444e19027002247dc04240378032362c004800500022f945e28d90806b00040048173000a006401a8f4d1c6a47dc7a281c3046a1a2c81b80a4806b0014007835b005f02cc0054027803600040048173000a003c00c804707c641f47a483bf08760d34011c24317ca311200dc0b3000200a400540098002005c71240058002005c01e81230002006c0028053007a003c0118009000200ec6768cc1192233ba004c023003600140008053007a003c1ab8fd30292002446d8d991ac601ec6cb4009800a003c0a485c11f863f2c0118001003600240148053007a24f43d48235017e36ac38b8035250d008e000801b001200a40028053001e0d5c0a4803b1f96009c79f8cdf1fa6008c6c483e51e6d009e002800f003605247e5803b0d8e00f40a290bb038a008e5f28625003600040298bb70ab63b1c00483ab0bbe1b1c01e800f06ae3f4c0268409015a0fbc01184310f1e443c1c24005800a000400d80530d8e0fa2002c01b004e2edc2ad82cd06ae053c5e1854f0d8e00f40078019001226642738001000a27348c289db231e3cda002c5df000242ec0e189a719be00140988d88804f006c0008053007a003c01b89cd008200fc03f802f0bf6009c004403f8036000402983e2806f006c0008053006e019c0148114806f006c0008053178628ba013cba509962edc2b4800100a6065400c8631007e03ac1e78079004d00d60a48fcb07e60e4c2b4843107ea0e14534813a804f175c4b7874d1825006e000804b02e600f41ab801b0f0a075c5e1814f00aa3cca00dc00f0096049c000801b18523d4200dc04b00363d4c00081731eb2003c01a8f3300522f0c6f18f5504e2009c12081c1094e263467140358096006c7a9800f007a00040b98f59002e0d5c01b8f55067a00d46f18d350022316a01bc001029e00da00dc001009605cc01e800f06ae006c5e18f591e66015c0a48145013617047a88ce3029e01447ab40578096006c5e18f33000205cc01e835703ae053c02ac0411ea1006e0078001009605cc3c2801b024e409c0a48843007a3d5402a81c3074a059c12f4055801e00f4025800102e61e1400d8f59029217041ab8f5117ca3d5c02a83031c9101567ab8001074e338c028cfd313f2363200dc001009605cc3c2803d001e3d647aa8f33005205246f18fc30036009c10281c303fe3d441188be513061ffa025c1e1000101160088510807b00647a080191d9900ce0088d32805700441cb400f8c3a0002006ceb900021874019800b001e05cc545800d1e860d5c015803d008a012c38980011e8a070c8c289db0fb603d4723404586ae00040a481271f86409c5ea871280570d5c004800102e63d3430e8e351e9605240938fc3204e2f543898ae522da362a006c00f1516000430e81730012002c0068f591e9e00ac01bcf5719223922015c357000205cc0228f58801b003c5458001001610e4515805500ae002c0078a8b087200045e280550c3a00c40158357145600cc01e800d074500ae0008a2b02e6))) (q (ReplayFast.packedGroup 5 0x495c3989085012e2dfc5a082c10f2216fc13383d4802b000c21c830f006221e469b85d500223aa2009c66f15f236b4003400f80062962006c001002e048c6698af9000d002e001800102e612041288355029e2be40218006800b003c009801b001a001405b800b00222f9a006c2cf07fa0052002c001001a05cc00280131a82397469d4005800600340008173000a001c010803a8037000c0098005000e0d4c000800d02e600ec40e90db00420944711814f0059004e0018013003a0014003800f007600040b9802104a200e4711802c8027003c0018001003a07040b98005000e007c009884f10ae20647e19027061e312c0ce817d004220741288231052208147ae81fb118204ac7ad40138006000400e8173000a001c0098017003e008c010881d04a23d7451981ad1fa23d6c1d084a700362f7a011c03b0039007e0018001003a05cc240803a803b00140038001002e24ea006c001002e1fea002c001002e048c0128023074e186c00081c1001a28ac8c080c5112a216443185810fae401c81b801f22d205f45bb852105661b8c1758004801b000c00081c102e6009401183a70c3610c4014836107ea0fbc0068811029245a40be86e305d60074923815110b20ac43eb8d7904ee007c40e8c4d189241ec290843707ed00761d3802906c2160430d8149102245a400e81c101de067441187db01c5007637181c10c3603dc00f87db0fae208c42c8c4b16ee2e3c18682b10e2a14542d18026801b10c41d3800100460094014836107ea0fbc2c0845f0382186c7e587d91f862e3c032801f003a312c5bb85150b4603a4123802b02aa0ff4006402b80062fda014c1c1074e186c427885710323f2c3ec8fc3204e0c3c5c7801f16ee45a40be86e30a2a168c06480e905661c5417584f710d209da012c023074e186c000802517ae07041428bf90a5e213c2d187d91f86007c6258b770a3603a4159830d0e2a009e27b829d0f862232012c14d0001008e1d3861b00460a1401183a7092e4432011c49300020e9c246804e8037232c5a090fd16fd006630d92b6802b12642499154801b000c7a7400980063faa003c0031cd1001613b84b7110e20ea001c003000a2f0c00640058046006c0078025000a002421d8001000e000c00a8173064a090c7fa8e4d21864172003c001000a006c0038019000636545e1800902e60d5c6c480411b22053c82c8e308033006c002800f064a000c00a8e51178600647224025800e00546b1401987f6034a003c00300360054000800902e6001400783570032001c0148fd31ca2391466081a708722f1404d83a70a7e12c4726905d17ca393a00cc0191786) (q (ReplayFast.packedGroup 2 0x39344f982ef18aa08d405f8e5309ce0a443ca8170801f000c7b18d8f03d6392a004c003001e000457c861d000e00340b980131e9e3d8c5e28f5b002a094424080171046006469b801100121ac200cc00307fa0a9486b83a11c9603bc85c8b40802f000c3a086251ec6218443c895f0032175427383a11d52) (ReplayFast.packedGroup 1 0x18005027e0002002c00500062f2c006800102e60d6457c80070c3a002400589a722ae0c3c0898861100a003c05d8d631caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40104 : (runProg 6 (evenMask 217) (s40104,get4 s40104 0) p40104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h69 h75 h85 h89 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40104 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5279,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1943,Z6294,Z1943,Z1943⟩,⟨(R u113 Z2553 113),Z7262,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z346,Z3704,Z346,Z346⟩,⟨Z1350,Z5513,Z1350,Z1350⟩,⟨(R u112 Z2073 112),Z6620,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2757 u50 50),(R Z7395 u75 75),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z607,Z3881,Z607,Z607⟩,⟨(R u96 Z1558 96),Z5749,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2227,Z6860,Z2227,Z2227⟩,⟨(R Z2996 u121 121),(R (R Z7580 u25 25) u89 89),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4877,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u33 33),Z5872,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2359 48),(R (R Z7084 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3181,Z7766,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z172,Z3503,Z172,Z172⟩,⟨(R u85 Z1131 85),Z5337,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1969,Z6392,Z1969,Z1969⟩,⟨(R u49 Z2590 49),Z7292,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z385,Z3764,Z385,Z385⟩,⟨Z1404,Z5560,Z1404,Z1404⟩,⟨(R (R Z2133 u73 73) u121 121),Z6712,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u55 Z2794 55),Z7421,(R u55 Z2794 55),(R u55 Z2794 55)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4452,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5786,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2255 48),(R Z6924 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3032,Z7612,Z3032,Z3032⟩⟩,⟨⟨Z967,Z4946,Z967,Z967⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨(R u48 Z2405 48),Z7140,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3249,Z7797,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z261,Z3613,Z261,Z261⟩,⟨(R u85 Z1188 85),Z5381,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1994 55),(R (R Z6499 u25 25) u89 89),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R Z2652 u50 50),(R Z7330 u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩⟩,⟨⟨(R u9 Z466 9),Z3820,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1444 96),Z5585,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,(R (R (R Z6768 u25 25) u75 75) u89 89),Z2167,Z2167⟩,⟨Z2866,Z7460,Z2866,Z2866⟩⟩,⟨⟨Z719,Z4652,Z719,Z719⟩,⟨(R u96 Z1649 96),Z5815,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2303,(R (R Z6991 u25 25) u89 89),Z2303,Z2303⟩,⟨Z3080,(R (R Z7697 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z992,Z5062,Z992,Z992⟩,⟨Z1854,Z6120,Z1854,Z1854⟩,⟨(R u48 Z2458 48),(R Z7182 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3318⟩⟩,⟨⟨⟨Z308,Z3649,Z308,Z308⟩,⟨(R u96 Z1241 96),Z5413,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z6552,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2686 49),(R Z7363 u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u9 Z515 9),Z3858,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1508,Z5681,Z1508,Z1508⟩,⟨Z2186,(R (R Z6830 u25 25) u89 89),Z2186,Z2186⟩,⟨Z2952,Z7495,Z2952,Z2952⟩⟩,⟨⟨(R Z773 u75 75),Z4783,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5846,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2335,(R Z7055 u75 75),Z2335,Z2335⟩,⟨Z3117,(R (R Z7716 u25 25) u89 89),Z3117,Z3117⟩⟩,⟨⟨Z1028,Z5196,Z1028,Z1028⟩,⟨(R Z1892 u33 33),Z6212,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2482 112),(R (R Z7239 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3456,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,Z5288,Z1113,Z1113⟩,⟨Z1954,Z6320,Z1954,Z1954⟩,⟨(R u113 Z2557 113),Z7266,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3716,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1356 u89 89),Z5526,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨Z2778,Z7401,Z2778,Z2778⟩⟩,⟨⟨(R Z616 u75 75),Z4280,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1573 32),Z5764,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2237 u75 75),Z6867,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3000,(R (R Z7585 u25 25) u89 89),Z3000,Z3000⟩⟩,⟨⟨Z927,Z4888,Z927,Z927⟩,⟨Z1797,Z5956,Z1797,Z1797⟩,⟨(R u112 Z2375 112),(R (R Z7118 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3190,Z7770,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z176,Z3510,Z176,Z176⟩,⟨Z1138,Z5354,Z1138,Z1138⟩,⟨Z1973,Z6412,Z1973,Z1973⟩,⟨(R u113 Z2605 113),(R Z7297 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z400,Z3771,Z400,Z400⟩,⟨(R (R Z1410 u75 75) u89 89),Z5565,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2144,Z6733,Z2144,Z2144⟩,⟨(R u55 Z2802 55),(R (R Z7437 u25 25) u89 89),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨Z1624,Z5792,Z1624,Z1624⟩,⟨(R u112 Z2269 112),Z6937,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3045,Z7617,Z3045,Z3045⟩⟩,⟨⟨Z972,Z4983,Z972,Z972⟩,⟨Z1828,(R (R Z6057 u25 25) u89 89),Z1828,Z1828⟩,⟨(R u48 Z2409 48),Z7147,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3258 u119 119),Z7811,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3619,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5389,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,(R (R Z6505 u25 25) u89 89),Z2010,Z2010⟩,⟨Z2670,(R (R (R Z7345 u25 25) u75 75) u89 89),Z2670,Z2670⟩⟩,⟨⟨Z475,Z3825,Z475,Z475⟩,⟨(R u96 Z1451 96),Z5621,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,(R Z6778 u75 75),Z2171,Z2171⟩,⟨(R Z2888 u119 119),Z7473,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z735,Z4688,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5824,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2315,Z7003,Z2315,Z2315⟩,⟨Z3087,(R (R Z7702 u25 25) u89 89),Z3087,Z3087⟩⟩,⟨⟨Z1014,Z5079,Z1014,Z1014⟩,⟨Z1859,Z6132,Z1859,Z1859⟩,⟨(R u48 Z2469 48),Z7188,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3654,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5417,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6572,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2698 49),(R Z7370 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z522,Z3862,Z522,Z522⟩,⟨(R u32 Z1523 32),Z5692,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2202,(R (R Z6834 u25 25) u89 89),Z2202,Z2202⟩,⟨Z2962,(R (R Z7515 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4812,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1750,Z5851,Z1750,Z1750⟩,⟨Z2339,(R Z7061 u75 75),Z2339,Z2339⟩,⟨Z3131,(R (R Z7721 u25 25) u89 89),Z3131,Z3131⟩⟩,⟨⟨Z1034,Z5213,Z1034,Z1034⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6238 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2495 49),(R (R Z7243 u25 25) u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3489,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1122 85),Z5308,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1958,Z6344,Z1958,Z1958⟩,⟨(R u55 (R u49 Z2576 49) 55),Z7271,(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩⟩,⟨⟨Z366,Z3741,Z366,Z366⟩,⟨Z1360,Z5547,Z1360,Z1360⟩,⟨(R u9 Z2090 9),Z6656,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2782 u117 117),Z7406,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R u9 Z625 9),Z4312,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1580 32),Z5770,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2241 u75 75),Z6892,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3009,Z7591,Z3009,Z3009⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4902,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1808,Z5980,Z1808,Z1808⟩,⟨(R u112 Z2385 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3208,Z7775,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z186,Z3528,Z186,Z186⟩,⟨Z1148,Z5362,Z1148,Z1148⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨(R Z2626 u119 119),(R Z7306 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z405,Z3794,Z405,Z405⟩,⟨(R u32 Z1414 32),Z5571,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,Z6742,Z2153,Z2153⟩,⟨(R u55 Z2808 55),(R (R Z7442 u25 25) u89 89),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨Z697,Z4568,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5801,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2279 112),(R (R Z6982 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3049 u121 121),(R (R Z7688 u25 25) u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z983 u81 81),Z5028,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,Z6068,Z1844,Z1844⟩,⟨(R u112 Z2430 112),Z7152,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,Z7821,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z289,Z3635,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5395,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,(R (R Z6512 u25 25) u89 89),Z2021,Z2021⟩,⟨Z2674,(R (R (R Z7350 u25 25) u75 75) u89 89),Z2674,Z2674⟩⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,⟨(R u96 Z1458 96),Z5631,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2178,Z6791,Z2178,Z2178⟩,⟨(R u49 Z2898 49),Z7481,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z743,Z4732,Z743,Z743⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5828,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2327,Z7021,Z2327,Z2327⟩,⟨Z3103,(R (R Z7706 u25 25) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z1018,Z5137,Z1018,Z1018⟩,⟨Z1865,Z6152,Z1865,Z1865⟩,⟨(R u112 Z2474 112),Z7199,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3337⟩⟩,⟨⟨⟨Z332,Z3661,Z332,Z332⟩,⟨Z1327,Z5465,Z1327,Z1327⟩,⟨(R u48 Z2050 48),Z6589,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2743,(R Z7376 u75 75),Z2743,Z2743⟩⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨(R u32 Z1534 32),Z5702,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2208,Z6839,Z2208,Z2208⟩,⟨(R Z2970 u50 50),(R (R Z7520 u25 25) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4837,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u66 66),Z5861,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2343,(R (R Z7071 u25 25) u89 89),Z2343,Z2343⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7726 u25 25) u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1038,Z5231,Z1038,Z1038⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6260 u75 75),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2506 113),Z7248,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨Z160,Z3496,Z160,Z160⟩,⟨(R u85 Z1127 85),Z5330,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1963,Z6364,Z1963,Z1963⟩,⟨(R u55 (R u49 Z2586 49) 55),Z7284,(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩⟩,⟨⟨Z379,Z3760,Z379,Z379⟩,⟨Z1379,Z5555,Z1379,Z1379⟩,⟨(R u9 Z2102 9),Z6680,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u55 Z2789 55),Z7415,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z648,Z4352,Z648,Z648⟩,⟨(R u96 Z1601 96),Z5778,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2248 48),Z6916,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3020,Z7599,Z3020,Z3020⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4921,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1812,Z6000,Z1812,Z1812⟩,⟨(R u112 Z2389 112),(R (R Z7127 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3223,Z7781,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3566,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1175 85),Z5370,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 Z1989 55),Z6448,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2646,(R Z7323 u75 75),Z2646,Z2646⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3800,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1426 32),Z5581,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2162,Z6758,Z2162,Z2162⟩,⟨Z2840,Z7454,Z2840,Z2840⟩⟩,⟨⟨Z705,Z4608,Z705,Z705⟩,⟨(R u96 Z1645 96),Z5811,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2286 112),(R (R Z6986 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3074,(R (R Z7692 u25 25) u89 89),Z3074,Z3074⟩⟩,⟨⟨(R Z988 u81 81),Z5053,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z6084,Z1848,Z1848⟩,⟨(R u112 Z2434 112),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7830,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3642,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5405,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u119 119),(R (R Z6532 u25 25) u89 89),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2678,(R Z7354 u75 75),Z2678,Z2678⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3850,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u85 Z1501 85),Z5668,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2182,(R (R Z6807 u25 25) u89 89),Z2182,Z2182⟩,⟨(R u49 Z2910 49),Z7488,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z764,Z4774,Z764,Z764⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨Z2331,Z7044,Z2331,Z2331⟩,⟨Z3108,(R (R Z7711 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z1023,Z5164,Z1023,Z1023⟩,⟨Z1869,(R (R Z6190 u25 25) u89 89),Z1869,Z1869⟩,⟨(R u112 Z2478 112),Z7217,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3352⟩⟩,⟨⟨⟨Z336,Z3668,Z336,Z336⟩,⟨Z1333,Z5503,Z1333,Z1333⟩,⟨(R u112 Z2065 112),Z6600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2750,(R Z7386 u75 75),Z2750,Z2750⟩⟩,⟨⟨Z590,Z3875,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5713,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2217,Z6849,Z2217,Z2217⟩,⟨Z2992,Z7531,Z2992,Z2992⟩⟩,⟨⟨Z894,Z4867,Z894,Z894⟩,⟨Z1770,Z5867,Z1770,Z1770⟩,⟨Z2347,Z7076,Z2347,Z2347⟩,⟨Z3163,Z7736,Z3163,Z3163⟩⟩,⟨⟨(R u85 Z1070 85),Z5257,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1929,(R Z6272 u75 75),Z1929,Z1929⟩,⟨(R u113 Z2549 113),Z7257,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3451,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5283,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,(R (R Z6306 u25 25) u89 89),Z1950,Z1950⟩,⟨(R u113 Z2554 113),Z7263,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3708,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1353,Z5514,Z1353,Z1353⟩,⟨(R u112 Z2074 112),Z6624,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2759 u50 50),(R Z7396 u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z611,Z4096,Z611,Z611⟩,⟨(R u96 Z1559 96),Z5751,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2229,Z6862,Z2229,Z2229⟩,⟨(R Z2997 u121 121),(R (R Z7581 u25 25) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4879,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1789 u3 3) u33 33),Z5930,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u48 Z2360 48),Z7087,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3182,Z7767,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z173,Z3505,Z173,Z173⟩,⟨Z1133,Z5339,Z1133,Z1133⟩,⟨Z1970,Z6396,Z1970,Z1970⟩,⟨(R u49 Z2591 49),(R Z7293 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,Z3765,Z386,Z386⟩,⟨(R (R Z1407 u75 75) u89 89),Z5562,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z6720 u25 25) u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u55 Z2795 55),(R (R Z7434 u25 25) u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z667 u73 73),Z4460,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1606 96),Z5787,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2259 48),(R Z6927 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3033,Z7613,Z3033,Z3033⟩⟩,⟨⟨Z968,Z4951,Z968,Z968⟩,⟨Z1819,Z6024,Z1819,Z1819⟩,⟨(R u48 Z2406 48),Z7144,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3250,Z7802,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z262,Z3615,Z262,Z262⟩,⟨Z1191,Z5384,Z1191,Z1191⟩,⟨(R u55 Z1996 55),(R (R Z6500 u25 25) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2659,(R Z7331 u75 75),Z2659,Z2659⟩⟩,⟨⟨(R u9 Z469 9),Z3821,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1445 96),Z5586,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,(R Z6770 u75 75),Z2168,Z2168⟩,⟨Z2878,Z7467,Z2878,Z2878⟩⟩,⟨⟨Z720,Z4660,Z720,Z720⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2312,Z6992,Z2312,Z2312⟩,⟨Z3081,(R (R Z7698 u25 25) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z993,Z5064,Z993,Z993⟩,⟨Z1856,(R (R Z6126 u25 25) u89 89),Z1856,Z1856⟩,⟨(R u48 Z2461 48),(R Z7185 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3320⟩⟩,⟨⟨⟨Z309,Z3651,Z309,Z309⟩,⟨(R u96 Z1242 96),Z5414,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z6560,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2687 49),(R Z7365 u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u9 Z516 9),Z3859,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u85 Z1512 85),Z5683,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2187,(R (R Z6831 u25 25) u89 89),Z2187,Z2187⟩,⟨Z2956,(R (R Z7512 u25 25) u89 89),Z2956,Z2956⟩⟩,⟨⟨Z774,Z4795,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5847,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2336,(R (R (R Z7057 u25 25) u75 75) u89 89),Z2336,Z2336⟩,⟨Z3118,(R (R Z7717 u25 25) u89 89),Z3118,Z3118⟩⟩,⟨⟨Z1029,Z5199,Z1029,Z1029⟩,⟨(R (R Z1893 u5 5) u33 33),Z6216,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2484 112),(R (R Z7240 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z5289,Z1114,Z1114⟩,⟨Z1955,Z6328,Z1955,Z1955⟩,⟨(R u113 Z2558 113),Z7267,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3722,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1357 u89 89),Z5529,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2084,Z6644,Z2084,Z2084⟩,⟨Z2779,Z7402,Z2779,Z2779⟩⟩,⟨⟨Z617,Z4292,Z617,Z617⟩,⟨(R u32 Z1575 32),Z5765,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2238 u75 75),Z6868,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3005,(R (R Z7586 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4899,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1798,Z5960,Z1798,Z1798⟩,⟨(R u112 Z2376 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3191,Z7771,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z177,Z3512,Z177,Z177⟩,⟨Z1139,Z5357,Z1139,Z1139⟩,⟨Z1974,Z6416,Z1974,Z1974⟩,⟨(R u113 Z2615 113),(R Z7300 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z401,Z3773,Z401,Z401⟩,⟨(R Z1411 u75 75),Z5568,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2145,(R (R Z6737 u25 25) u89 89),Z2145,Z2145⟩,⟨(R u55 Z2804 55),(R (R Z7438 u25 25) u89 89),(R u55 Z2804 55),(R u55 Z2804 55)⟩⟩,⟨⟨Z676,Z4512,Z676,Z676⟩,⟨(R u32 Z1629 32),Z5793,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2273 112),(R (R Z6948 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3046 u121 121),Z7621,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z979,Z4993,Z979,Z979⟩,⟨Z1834,(R (R Z6058 u25 25) u89 89),Z1834,Z1834⟩,⟨(R u48 Z2410 48),Z7149,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3260,Z7815,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3620,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5391,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,(R (R Z6506 u25 25) u89 89),Z2014,Z2014⟩,⟨Z2671,(R (R (R Z7346 u25 25) u75 75) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z497,Z3827,Z497,Z497⟩,⟨(R u96 Z1452 96),Z5624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2172,(R (R Z6782 u25 25) u89 89),Z2172,Z2172⟩,⟨(R Z2890 u119 119),Z7474,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z738,Z4692,Z738,Z738⟩,⟨(R u96 Z1656 96),Z5825,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2317,Z7004,Z2317,Z2317⟩,⟨Z3088,(R (R Z7703 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z1015,Z5087,Z1015,Z1015⟩,⟨Z1860,Z6136,Z1860,Z1860⟩,⟨(R u48 Z2471 48),(R (R Z7191 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3656,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1307,Z5430,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6576,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2734,(R Z7371 u75 75),Z2734,Z2734⟩⟩,⟨⟨(R u9 Z524 9),Z3863,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1530 32),Z5694,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2203,(R (R Z6836 u25 25) u89 89),Z2203,Z2203⟩,⟨Z2965,(R (R Z7516 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4822,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,Z5857,Z1752,Z1752⟩,⟨Z2340,(R Z7063 u75 75),Z2340,Z2340⟩,⟨Z3141,(R (R Z7722 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z1035,Z5221,Z1035,Z1035⟩,⟨Z1899,(R Z6240 u75 75),Z1899,Z1899⟩,⟨(R u49 Z2496 49),(R (R Z7245 u25 25) u89 89),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R u85 Z1124 85),Z5309,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1959,Z6348,Z1959,Z1959⟩,⟨(R u49 Z2577 49),Z7273,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z374,Z3756,Z374,Z374⟩,⟨Z1368,Z5548,Z1368,Z1368⟩,⟨(R u9 Z2093 9),Z6664,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2783 u117 117),Z7408,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R u9 Z631 9),Z4332,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1582 32),Z5773,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2242,(R (R Z6906 u25 25) u89 89),Z2242,Z2242⟩,⟨Z3012,Z7594,Z3012,Z3012⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4903,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1809,(R (R Z5988 u25 25) u89 89),Z1809,Z1809⟩,⟨(R u112 Z2386 112),(R (R Z7123 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3210,Z7776,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z187,Z3533,Z187,Z187⟩,⟨(R u55 Z1155 55),Z5363,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1978,Z6432,Z1978,Z1978⟩,⟨Z2628,(R Z7307 u75 75),Z2628,Z2628⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3795,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1419 32),Z5573,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2156,(R Z6748 u75 75),Z2156,Z2156⟩,⟨(R u55 Z2809 55),(R (R Z7443 u25 25) u89 89),(R u55 Z2809 55),(R u55 Z2809 55)⟩⟩,⟨⟨Z702,Z4584,Z702,Z702⟩,⟨(R u32 Z1642 32),Z5803,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2280 112),(R (R Z6983 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3051 u121 121),(R (R Z7689 u25 25) u89 89),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z984 u81 81),Z5035,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z6072,Z1845,Z1845⟩,⟨(R u112 Z2431 112),Z7153,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7822,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z293,Z3637,Z293,Z293⟩,⟨(R u32 Z1219 32),Z5396,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2024 u119 119),(R (R Z6516 u25 25) u89 89),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2675,(R (R (R Z7351 u25 25) u75 75) u89 89),Z2675,Z2675⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3842,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1466,Z5634,Z1466,Z1466⟩,⟨Z2179,(R (R Z6795 u25 25) u89 89),Z2179,Z2179⟩,⟨(R u49 Z2901 49),Z7482,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z747,Z4742,Z747,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5832,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2328,(R Z7037 u75 75),Z2328,Z2328⟩,⟨Z3104,(R (R Z7707 u25 25) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z1019,Z5149,Z1019,Z1019⟩,⟨Z1866,Z6160,Z1866,Z1866⟩,⟨(R u112 Z2475 112),Z7200,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3339⟩⟩,⟨⟨⟨Z333,Z3663,Z333,Z333⟩,⟨(R Z1328 u25 25),Z5480,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2058 112),Z6591,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2744,(R Z7377 u75 75),Z2744,Z2744⟩⟩,⟨⟨Z565,Z3869,Z565,Z565⟩,⟨(R u32 Z1535 32),Z5704,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2209,Z6841,Z2209,Z2209⟩,⟨(R Z2971 u50 50),(R (R Z7521 u25 25) u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4848,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u66 66),Z5862,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2344,Z7072,Z2344,Z2344⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7730 u25 25) u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1039,Z5234,Z1039,Z1039⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6264 u75 75),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u113 Z2509 113),Z7249,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨Z161,Z3498,Z161,Z161⟩,⟨(R u85 Z1128 85),Z5332,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1966,Z6372,Z1966,Z1966⟩,⟨(R u55 (R u49 Z2587 49) 55),Z7286,(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩⟩,⟨⟨Z380,Z3761,Z380,Z380⟩,⟨Z1380,Z5557,Z1380,Z1380⟩,⟨(R Z2104 u33 33),Z6684,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u55 Z2790 55),Z7416,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z654,Z4392,Z654,Z654⟩,⟨(R u96 Z1602 96),Z5779,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6921 u25 25) u75 75) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3023,Z7603,Z3023,Z3023⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4928,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1814,Z6004,Z1814,Z1814⟩,⟨(R u112 Z2390 112),Z7130,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u55 Z3225 55),Z7785,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3569,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1177 85),Z5373,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1990,(R (R Z6494 u25 25) u89 89),Z1990,Z1990⟩,⟨Z2647,(R Z7325 u75 75),Z2647,Z2647⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3810,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1431 32),Z5582,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6759,Z2164,Z2164⟩,⟨(R u55 Z2841 55),Z7455,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z706,Z4620,Z706,Z706⟩,⟨(R u96 Z1646 96),Z5812,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2287 112),(R (R Z6987 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3075,(R (R Z7694 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z989,Z5054,Z989,Z989⟩,⟨Z1850,Z6092,Z1850,Z1850⟩,⟨(R u112 Z2435 112),(R Z7178 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7831,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3644,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z5407,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u119 119),Z6536,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2679,(R Z7355 u75 75),Z2679,Z2679⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3852,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1502,Z5669,Z1502,Z1502⟩,⟨Z2183,Z6808,Z2183,Z2183⟩,⟨Z2946,(R (R Z7490 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z765,Z4775,Z765,Z765⟩,⟨Z1723,Z5836,Z1723,Z1723⟩,⟨Z2332,Z7045,Z2332,Z2332⟩,⟨Z3109,(R (R Z7712 u25 25) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z1024,Z5177,Z1024,Z1024⟩,⟨Z1870,(R (R Z6192 u25 25) u89 89),Z1870,Z1870⟩,⟨(R u112 Z2479 112),Z7220,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3357⟩⟩,⟨⟨⟨Z343,Z3670,Z343,Z343⟩,⟨Z1347,Z5505,Z1347,Z1347⟩,⟨(R u112 Z2067 112),Z6604,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2754,(R Z7387 u75 75),Z2754,Z2754⟩⟩,⟨⟨Z591,Z3876,Z591,Z591⟩,⟨(R u96 Z1549 96),Z5714,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2218,Z6850,Z2218,Z2218⟩,⟨(R Z2993 u121 121),Z7538,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4868,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1773,Z5869,Z1773,Z1773⟩,⟨Z2348,Z7077,Z2348,Z2348⟩,⟨Z3165,Z7748,Z3165,Z3165⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5269,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1930,(R Z6276 u75 75),Z1930,Z1930⟩,⟨(R u113 Z2550 113),Z7258,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5284,Z1095,Z1095⟩,⟨Z1951,(R (R Z6308 u25 25) u89 89),Z1951,Z1951⟩,⟨(R u113 Z2555 113),Z7264,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3710,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1354 u89 89),Z5520,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2076 112),Z6628,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2775,(R Z7397 u75 75),Z2775,Z2775⟩⟩,⟨⟨(R Z612 u75 75),Z4100,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1560 96),Z5757,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2232,Z6863,Z2232,Z2232⟩,⟨Z2998,(R (R Z7582 u25 25) u89 89),Z2998,Z2998⟩⟩,⟨⟨Z920,Z4880,Z920,Z920⟩,⟨(R (R Z1791 u3 3) u33 33),Z5934,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u48 Z2362 48),(R (R Z7096 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,Z7768,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z174,Z3506,Z174,Z174⟩,⟨Z1134,Z5343,Z1134,Z1134⟩,⟨Z1971,Z6400,Z1971,Z1971⟩,⟨(R u113 Z2603 113),(R Z7294 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3767,Z391,Z391⟩,⟨(R Z1408 u89 89),Z5563,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6724,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u55 Z2796 55),(R (R Z7435 u25 25) u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4464,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),Z5788,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2260 48),(R Z6931 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3034,Z7615,Z3034,Z3034⟩⟩,⟨⟨Z969,Z4957,Z969,Z969⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R u48 Z2407 48),Z7145,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3253,Z7805,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z263,Z3616,Z263,Z263⟩,⟨(R Z1199 u119 119),Z5386,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2004,(R (R Z6502 u25 25) u89 89),Z2004,Z2004⟩,⟨Z2663,(R (R (R Z7343 u25 25) u75 75) u89 89),Z2663,Z2663⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R u96 Z1446 96),Z5597,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2169,(R Z6771 u75 75),Z2169,Z2169⟩,⟨Z2879,Z7468,Z2879,Z2879⟩⟩,⟨⟨Z721,Z4664,Z721,Z721⟩,⟨(R u96 Z1652 96),Z5819,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2313,Z7001,Z2313,Z2313⟩,⟨Z3082,(R (R Z7699 u25 25) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z999,Z5065,Z999,Z999⟩,⟨Z1857,(R (R Z6128 u25 25) u89 89),Z1857,Z1857⟩,⟨(R u48 Z2462 48),(R Z7186 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3322⟩⟩,⟨⟨⟨Z310,Z3652,Z310,Z310⟩,⟨(R u96 Z1244 96),Z5415,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z6564,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7367 u75 75),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z518,Z3860,Z518,Z518⟩,⟨(R Z1515 u89 89),Z5684,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2188,(R (R Z6832 u25 25) u89 89),Z2188,Z2188⟩,⟨Z2958,(R (R Z7513 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R Z775 u75 75),Z4798,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5848,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2337,(R Z7059 u75 75),Z2337,Z2337⟩,⟨Z3126,(R (R Z7718 u25 25) u89 89),Z3126,Z3126⟩⟩,⟨⟨Z1030,Z5202,Z1030,Z1030⟩,⟨(R (R Z1894 u5 5) u33 33),Z6224,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2485 112),(R (R Z7241 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1116 u21 21),Z5291,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1956,Z6332,Z1956,Z1956⟩,⟨Z2574,Z7269,Z2574,Z2574⟩⟩,⟨⟨Z353,Z3724,Z353,Z353⟩,⟨(R Z1358 u89 89),Z5531,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u9 Z2087 9),Z6648,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2780,Z7404,Z2780,Z2780⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5766,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2239 u75 75),Z6886,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3006,(R (R Z7587 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R Z931 u81 81),Z4900,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1799,Z5964,Z1799,Z1799⟩,⟨(R u112 Z2377 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3206,Z7773,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z184,Z3514,Z184,Z184⟩,⟨Z1140,Z5359,Z1140,Z1140⟩,⟨Z1975,Z6420,Z1975,Z1975⟩,⟨(R u113 Z2616 113),(R Z7301 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z403,Z3774,Z403,Z403⟩,⟨(R (R Z1412 u75 75) u89 89),Z5569,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2146,Z6740,Z2146,Z2146⟩,⟨(R u55 Z2805 55),(R (R Z7439 u25 25) u89 89),(R u55 Z2805 55),(R u55 Z2805 55)⟩⟩,⟨⟨Z694,Z4532,Z694,Z694⟩,⟨(R u32 Z1633 32),Z5794,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2274 112),(R (R Z6960 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3047 u121 121),Z7626,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z980,Z5001,Z980,Z980⟩,⟨Z1839,(R (R Z6059 u25 25) u89 89),Z1839,Z1839⟩,⟨(R u112 Z2428 112),Z7150,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3261 u119 119),Z7817,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z287,Z3632,Z287,Z287⟩,⟨(R u32 Z1215 32),Z5393,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,(R (R Z6507 u25 25) u89 89),Z2016,Z2016⟩,⟨Z2672,(R (R (R Z7347 u25 25) u75 75) u89 89),Z2672,Z2672⟩⟩,⟨⟨Z498,Z3828,Z498,Z498⟩,⟨(R u96 Z1456 96),Z5628,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,Z6784,Z2176,Z2176⟩,⟨(R Z2891 u119 119),Z7477,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z739,Z4720,Z739,Z739⟩,⟨(R u96 Z1657 96),Z5826,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2318,Z7008,Z2318,Z2318⟩,⟨Z3092,(R (R Z7704 u25 25) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z1016,Z5092,Z1016,Z1016⟩,⟨Z1863,Z6140,Z1863,Z1863⟩,⟨(R u112 Z2472 112),Z7193,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3333⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3658,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨(R u48 Z2047 48),Z6580,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2736,(R Z7372 u75 75),Z2736,Z2736⟩⟩,⟨⟨(R u9 Z525 9),Z3864,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1531 32),Z5697,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2204,(R (R Z6837 u25 25) u89 89),Z2204,Z2204⟩,⟨(R Z2967 u50 50),(R (R Z7517 u25 25) u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4825,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1759,Z5858,Z1759,Z1759⟩,⟨Z2341,(R Z7065 u75 75),Z2341,Z2341⟩,⟨Z3147,(R (R Z7724 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z1036,Z5226,Z1036,Z1036⟩,⟨(R Z1919 u69 69),(R (R (R Z6250 u25 25) u75 75) u89 89),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u49 Z2499 49),(R (R Z7246 u25 25) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨Z158,Z3493,Z158,Z158⟩,⟨(R u85 Z1125 85),Z5311,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1960,(R (R Z6360 u25 25) u89 89),Z1960,Z1960⟩,⟨(R u49 Z2578 49),Z7280,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z377,Z3758,Z377,Z377⟩,⟨Z1369,Z5549,Z1369,Z1369⟩,⟨(R u9 Z2096 9),Z6668,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2784 u117 117),(R (R Z7412 u25 25) u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R u9 Z637 9),Z4340,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1599 96),Z5775,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2243 48),Z6908,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3015,Z7597,Z3015,Z3015⟩⟩,⟨⟨Z936,Z4909,Z936,Z936⟩,⟨Z1810,Z5992,Z1810,Z1810⟩,⟨(R u112 Z2387 112),(R (R Z7125 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3211,Z7777,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3563,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u55 Z1167 55),Z5365,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1980 55),Z6440,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2637,(R (R (R Z7309 u25 25) u75 75) u89 89),Z2637,Z2637⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3797,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1420 32),Z5574,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2158,(R (R Z6753 u25 25) u89 89),Z2158,Z2158⟩,⟨(R u55 Z2810 55),Z7451,(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨Z703,Z4588,Z703,Z703⟩,⟨(R u96 Z1643 96),Z5805,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2281 112),(R (R Z6984 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3052,(R (R Z7690 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨(R Z985 u81 81),Z5041,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,Z6076,Z1846,Z1846⟩,⟨(R u112 Z2432 112),Z7157,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7824,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3639,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),Z5399,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2025,(R (R Z6524 u25 25) u89 89),Z2025,Z2025⟩,⟨Z2676,(R (R (R Z7352 u25 25) u75 75) u89 89),Z2676,Z2676⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3847,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1489 u25 25),Z5649,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2180,Z6796,Z2180,Z2180⟩,⟨(R u49 Z2904 49),Z7486,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z748,Z4758,Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5833,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2329,Z7038,Z2329,Z2329⟩,⟨Z3105,(R (R Z7709 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨Z1021,Z5150,Z1021,Z1021⟩,⟨Z1867,Z6164,Z1867,Z1867⟩,⟨(R u112 Z2476 112),(R (R Z7204 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3341⟩⟩,⟨⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R Z1329 u25 25),Z5482,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2061 112),Z6592,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2748,(R Z7380 u75 75),Z2748,Z2748⟩⟩,⟨⟨Z567,Z3870,Z567,Z567⟩,⟨(R u96 Z1546 96),Z5706,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2211,Z6842,Z2211,Z2211⟩,⟨Z2988,Z7522,Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4860,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u66 66),Z5863,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2345,Z7073,Z2345,Z2345⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7731 u25 25) u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1040,Z5246,Z1040,Z1040⟩,⟨Z1924,(R Z6266 u75 75),Z1924,Z1924⟩,⟨(R u113 Z2513 113),Z7252,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3500,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5333,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1967,Z6374,Z1967,Z1967⟩,⟨(R u55 (R u49 Z2588 49) 55),Z7290,(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩⟩,⟨⟨Z382,Z3762,Z382,Z382⟩,⟨(R Z1383 u25 25),Z5558,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2110,Z6704,Z2110,Z2110⟩,⟨(R u55 Z2791 55),Z7417,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z660,Z4444,Z660,Z660⟩,⟨(R u96 Z1603 96),Z5784,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2253 48),(R Z6922 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3025,Z7607,Z3025,Z3025⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4931,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨(R u48 Z2402 48),Z7138,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u55 Z3229 55),Z7790,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3579,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 Z1185 85),Z5374,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1991 55),(R (R Z6496 u25 25) u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2648,(R Z7326 u75 75),Z2648,Z2648⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3813,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1432 32),Z5583,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6762,Z2165,Z2165⟩,⟨(R u55 Z2843 55),Z7456,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z714,Z4624,Z714,Z714⟩,⟨(R u96 Z1647 96),Z5813,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2292,(R (R Z6989 u25 25) u89 89),Z2292,Z2292⟩,⟨Z3077,(R (R Z7695 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z990,Z5055,Z990,Z990⟩,⟨Z1852,(R Z6108 u75 75),Z1852,Z1852⟩,⟨(R u112 Z2436 112),(R Z7180 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7832,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3645,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1236 96),Z5408,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u119 119),Z6540,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2680,(R Z7359 u75 75),Z2680,Z2680⟩⟩,⟨⟨(R Z511 u66 66),Z3854,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u85 Z1506 85),Z5671,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2184,Z6809,Z2184,Z2184⟩,⟨Z2947,Z7491,Z2947,Z2947⟩⟩,⟨⟨Z770,Z4778,Z770,Z770⟩,⟨(R (R Z1733 u33 33) u50 50),Z5837,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2333,Z7047,Z2333,Z2333⟩,⟨Z3112,(R (R Z7713 u25 25) u89 89),Z3112,Z3112⟩⟩,⟨⟨Z1025,Z5189,Z1025,Z1025⟩,⟨Z1871,Z6196,Z1871,Z1871⟩,⟨(R u112 Z2480 112),Z7224,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3359⟩⟩,⟨⟨⟨Z344,Z3672,Z344,Z344⟩,⟨Z1348,Z5507,Z1348,Z1348⟩,⟨(R u112 Z2070 112),Z6608,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2755 u50 50),(R Z7390 u75 75),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z605,Z3878,Z605,Z605⟩,⟨(R u96 Z1556 96),Z5729,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2223,Z6851,Z2223,Z2223⟩,⟨(R Z2994 u121 121),(R (R Z7578 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4874,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1786 u33 33),Z5870,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2349 48),Z7079,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3177,Z7749,Z3177,Z3177⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5276,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1931,(R Z6284 u75 75),Z1931,Z1931⟩,⟨(R u113 Z2551 113),Z7259,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z3454,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z5286,Z1111,Z1111⟩,⟨Z1953,Z6312,Z1953,Z1953⟩,⟨(R u113 Z2556 113),Z7265,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3713,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1355 u89 89),Z5524,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2079,Z6632,Z2079,Z2079⟩,⟨Z2776,(R (R Z7400 u25 25) u89 89),Z2776,Z2776⟩⟩,⟨⟨(R Z614 u75 75),Z4164,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1561 96),Z5760,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2236,Z6864,Z2236,Z2236⟩,⟨Z2999,(R (R Z7583 u25 25) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z922,Z4882,Z922,Z922⟩,⟨Z1796,Z5942,Z1796,Z1796⟩,⟨(R u48 Z2364 48),Z7099,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3189,Z7769,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z175,Z3509,Z175,Z175⟩,⟨Z1137,Z5353,Z1137,Z1137⟩,⟨Z1972,(R (R Z6408 u25 25) u89 89),Z1972,Z1972⟩,⟨(R u113 Z2604 113),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3769,Z392,Z392⟩,⟨(R (R Z1409 u75 75) u89 89),Z5564,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨(R u55 Z2797 55),(R (R Z7436 u25 25) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4468,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z5789,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2261 48),(R (R Z6935 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3044,Z7616,Z3044,Z3044⟩⟩,⟨⟨Z971,Z4970,Z971,Z971⟩,⟨Z1822,(R Z6040 u75 75),Z1822,Z1822⟩,⟨(R u48 Z2408 48),Z7146,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3256,Z7806,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z267,Z3617,Z267,Z267⟩,⟨(R u32 Z1209 32),Z5388,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,(R (R Z6504 u25 25) u89 89),Z2007,Z2007⟩,⟨Z2664,(R (R (R Z7344 u25 25) u75 75) u89 89),Z2664,Z2664⟩⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,⟨(R u96 Z1450 96),Z5616,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,(R Z6772 u75 75),Z2170,Z2170⟩,⟨(R Z2887 u119 119),Z7472,(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z723,Z4668,Z723,Z723⟩,⟨(R u96 Z1653 96),Z5823,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2314,Z7002,Z2314,Z2314⟩,⟨Z3086,(R (R Z7700 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z1005,Z5072,Z1005,Z1005⟩,⟨Z1858,Z6130,Z1858,Z1858⟩,⟨(R u48 Z2465 48),(R Z7187 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3326⟩⟩,⟨⟨⟨Z320,Z3653,Z320,Z320⟩,⟨(R u96 Z1245 96),Z5416,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z6568,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7369 u75 75),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨(R u32 Z1520 32),Z5686,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2189,(R (R Z6833 u25 25) u89 89),Z2189,Z2189⟩,⟨Z2959,(R (R Z7514 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4803,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z5849,Z1749,Z1749⟩,⟨Z2338,(R Z7060 u75 75),Z2338,Z2338⟩,⟨Z3130,(R (R Z7720 u25 25) u89 89),Z3130,Z3130⟩⟩,⟨⟨Z1031,Z5207,Z1031,Z1031⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6236 u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),(R (R Z7242 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,Z5297,Z1121,Z1121⟩,⟨Z1957,Z6340,Z1957,Z1957⟩,⟨Z2575,Z7270,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3733,Z354,Z354⟩,⟨Z1359,Z5543,Z1359,Z1359⟩,⟨Z2089,Z6652,Z2089,Z2089⟩,⟨(R Z2781 u117 117),Z7405,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z622,Z4304,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5767,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2240 u75 75),(R (R Z6890 u25 25) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3008,Z7590,Z3008,Z3008⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4901,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1800,(R Z5968 u75 75),Z1800,Z1800⟩,⟨(R u112 Z2378 112),(R (R Z7121 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3207,Z7774,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z185,Z3515,Z185,Z185⟩,⟨Z1147,Z5360,Z1147,Z1147⟩,⟨Z1976,Z6424,Z1976,Z1976⟩,⟨(R u113 Z2617 113),(R Z7304 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z404,Z3793,Z404,Z404⟩,⟨Z1413,Z5570,Z1413,Z1413⟩,⟨Z2150,Z6741,Z2150,Z2150⟩,⟨(R u55 Z2807 55),(R (R Z7441 u25 25) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z695,Z4564,Z695,Z695⟩,⟨(R u32 Z1634 32),Z5798,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2275 112),Z6964,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3048 u121 121),Z7632,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z981,Z5020,Z981,Z981⟩,⟨Z1843,(R (R Z6060 u25 25) u89 89),Z1843,Z1843⟩,⟨(R u112 Z2429 112),Z7151,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3262 u119 119),Z7818,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z288,Z3633,Z288,Z288⟩,⟨(R u32 Z1216 32),Z5394,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,(R (R Z6508 u25 25) u89 89),Z2018,Z2018⟩,⟨Z2673,(R (R (R Z7348 u25 25) u75 75) u89 89),Z2673,Z2673⟩⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,⟨(R u96 Z1457 96),Z5630,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,⟨(R u49 Z2895 49),Z7478,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z741,Z4728,Z741,Z741⟩,⟨(R u96 Z1658 96),Z5827,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2326,Z7016,Z2326,Z2326⟩,⟨Z3101,(R (R Z7705 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z1017,Z5125,Z1017,Z1017⟩,⟨Z1864,Z6148,Z1864,Z1864⟩,⟨(R u112 Z2473 112),Z7196,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3335⟩⟩,⟨⟨⟨Z331,Z3660,Z331,Z331⟩,⟨Z1325,Z5453,Z1325,Z1325⟩,⟨(R u48 Z2048 48),Z6584,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2742,(R Z7374 u75 75),Z2742,Z2742⟩⟩,⟨⟨(R u9 Z528 9),Z3866,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1532 32),Z5701,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2205,(R (R Z6838 u25 25) u89 89),Z2205,Z2205⟩,⟨(R Z2968 u50 50),(R (R Z7519 u25 25) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4836,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1760 u66 66),Z5859,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2342,Z7068,Z2342,Z2342⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7725 u25 25) u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1037,Z5227,Z1037,Z1037⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z6252 u25 25) u75 75) u89 89),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z7247 u25 25) u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨Z159,Z3495,Z159,Z159⟩,⟨(R u85 Z1126 85),Z5312,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1962,Z6362,Z1962,Z1962⟩,⟨(R u49 Z2579 49),Z7282,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z378,Z3759,Z378,Z378⟩,⟨Z1377,Z5550,Z1377,Z1377⟩,⟨(R u9 Z2099 9),Z6672,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2785 u117 117),Z7414,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z647,Z4348,Z647,Z647⟩,⟨(R u96 Z1600 96),Z5776,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2247 48),Z6912,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3018,Z7598,Z3018,Z3018⟩⟩,⟨⟨Z941,Z4912,Z941,Z941⟩,⟨Z1811,Z5996,Z1811,Z1811⟩,⟨(R u112 Z2388 112),(R (R Z7126 u25 25) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u55 Z3222 55),Z7779,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3564,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u55 Z1168 55),Z5369,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1988,Z6444,Z1988,Z1988⟩,⟨Z2645,(R (R (R Z7321 u25 25) u75 75) u89 89),Z2645,Z2645⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3799,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1425 32),Z5576,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2159,Z6755,Z2159,Z2159⟩,⟨(R u55 Z2813 55),Z7453,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z704,Z4596,Z704,Z704⟩,⟨(R u96 Z1644 96),Z5807,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2285 112),(R (R Z6985 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3054,(R (R Z7691 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z986 u81 81),Z5044,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,Z6080,Z1847,Z1847⟩,⟨(R u112 Z2433 112),(R Z7173 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7826,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3641,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z5404,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2026 u119 119),(R (R Z6528 u25 25) u89 89),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2677,(R Z7353 u75 75),Z2677,Z2677⟩⟩,⟨⟨(R Z508 u73 73),Z3849,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u85 Z1500 85),Z5651,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2181,Z6798,Z2181,Z2181⟩,⟨(R u49 Z2907 49),Z7487,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z749,Z4768,Z749,Z749⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5834,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2330,(R (R Z7042 u25 25) u89 89),Z2330,Z2330⟩,⟨Z3106,(R (R Z7710 u25 25) u89 89),Z3106,Z3106⟩⟩,⟨⟨Z1022,Z5156,Z1022,Z1022⟩,⟨Z1868,Z6168,Z1868,Z1868⟩,⟨(R u112 Z2477 112),(R (R Z7216 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3351⟩⟩,⟨⟨⟨Z335,Z3666,Z335,Z335⟩,⟨(R Z1330 u25 25),Z5490,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2064 112),Z6596,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2749,(R Z7382 u75 75),Z2749,Z2749⟩⟩,⟨⟨Z588,Z3874,Z588,Z588⟩,⟨(R u96 Z1547 96),Z5707,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2212,Z6847,Z2212,Z2212⟩,⟨Z2989,Z7525,Z2989,Z2989⟩⟩,⟨⟨Z883,Z4861,Z883,Z883⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨Z2346,Z7075,Z2346,Z2346⟩,⟨Z3158,(R (R Z7732 u25 25) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z1041,Z5249,Z1041,Z1041⟩,⟨Z1925,(R Z6267 u75 75),Z1925,Z1925⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7256,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3501,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1130 85),Z5336,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1968,Z6380,Z1968,Z1968⟩,⟨(R u49 Z2589 49),Z7291,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z383,Z3763,Z383,Z383⟩,⟨Z1395,Z5559,Z1395,Z1395⟩,⟨(R Z2130 u121 121),Z6708,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u55 Z2792 55),Z7420,(R u55 Z2792 55),(R u55 Z2792 55)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4448,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5785,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2254 48),(R Z6923 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3031,Z7611,Z3031,Z3031⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4940,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1817,Z6012,Z1817,Z1817⟩,⟨(R u48 Z2403 48),Z7139,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3234,Z7795,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z247,Z3589,Z247,Z247⟩,⟨(R u85 Z1186 85),Z5376,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1993 55),(R (R Z6497 u25 25) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2651 u50 50),(R Z7329 u75 75),(R Z2651 u50 50),(R Z2651 u50 50)⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨(R u96 Z1440 96),Z5584,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2166,Z6763,Z2166,Z2166⟩,⟨(R u55 Z2844 55),Z7458,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z718,Z4644,Z718,Z718⟩,⟨(R u96 Z1648 96),Z5814,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2295,(R (R Z6990 u25 25) u89 89),Z2295,Z2295⟩,⟨Z3078,(R (R Z7696 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z991,Z5056,Z991,Z991⟩,⟨Z1853,Z6116,Z1853,Z1853⟩,⟨(R u112 Z2437 112),(R Z7181 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7852,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z300,Z3647,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5412,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z6548,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7361 u75 75),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨(R u9 Z513 9),Z3855,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u85 Z1507 85),Z5679,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2185,(R (R Z6829 u25 25) u89 89),Z2185,Z2185⟩,⟨Z2950,Z7492,Z2950,Z2950⟩⟩,⟨⟨(R Z771 u75 75),Z4780,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5842,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2334,Z7052,Z2334,Z2334⟩,⟨Z3115,(R (R Z7715 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z1027,Z5191,Z1027,Z1027⟩,⟨Z1873,Z6206,Z1873,Z1873⟩,⟨(R u112 Z2481 112),(R (R Z7238 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3372⟩⟩,⟨⟨⟨Z345,Z3677,Z345,Z345⟩,⟨Z1349,Z5508,Z1349,Z1349⟩,⟨(R u112 Z2071 112),Z6612,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2756 u50 50),(R Z7391 u75 75),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z606,Z3880,Z606,Z606⟩,⟨(R u96 Z1557 96),Z5747,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2226,Z6858,Z2226,Z2226⟩,⟨(R Z2995 u121 121),(R (R Z7579 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4875,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5871,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2351 48),Z7081,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3179,Z7760,Z3179,Z3179⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5277,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1934,(R Z6288 u75 75),Z1934,Z1934⟩,⟨(R u113 Z2552 113),Z7260,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40104 ok40104)
